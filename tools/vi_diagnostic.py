"""Generate a source-bound, non-certifying diagnostic for a frozen VI guard."""
from pathlib import Path
import re

TEMPLATE = Path(__file__).with_name('vi_trace_template.lean')
NAMESPACE = 'AxiomInfer.PreRustVIRun'
NORMAL = re.compile(r'^\(stochasticRun (mfUpdate|frUpdate) (\[.*\]) (\(mf 2\)|\(fr 2 \(-1\)\))\)\.any (\(fun s => .*\))$')


def source(text, case_id):
    """Retain the original schedule/initial state/final predicate verbatim.

    The trace deliberately does not count towards the registered guard result.
    Case 017 is the separate empty-batch failure fixture; replay its exact
    boolean in a runtime main without altering its expression.
    """
    lines = text.splitlines()
    guards = [line[len('#guard '):] for line in lines if line.startswith('#guard ')]
    if len(guards) != 1 or lines[-1] != 'end ' + NAMESPACE:
        raise ValueError('VI diagnostic requires exactly one original guard')
    guard = guards[0]
    header = '\n'.join(line for line in lines[:-1]
                       if not line.startswith(('#guard ', '-- ' + case_id + ':'))) + '\n'
    normal = NORMAL.fullmatch(guard)
    if normal:
        step, schedule, initial, predicate = normal.groups()
        trace, snapshot = ('traceMF', 'snapshotMF') if step == 'mfUpdate' else ('traceFR', 'snapshotFR')
        body = (f'  let out ← traceRun {trace} {snapshot} {schedule} {initial}\n'
                f'  let passed : Bool := out.any {predicate}\n')
    elif case_id == 'virun-017':
        body = f'  let passed : Bool := {guard}\n'
    else:
        raise ValueError('unknown VI diagnostic guard shape: ' + case_id)
    return (header + TEMPLATE.read_text(encoding='utf-8') + '\n'
            'def diagnosticMain : IO UInt32 := do\n'
            f'  traceLog "START {case_id} diagnostic (not a registered guard)"\n'
            + body + '  traceLog (s!"FINAL predicate={passed}")\n'
            '  return if passed then 0 else 1\n'
            f'end {NAMESPACE}\n'
            f'def main : IO UInt32 := {NAMESPACE}.diagnosticMain\n')
