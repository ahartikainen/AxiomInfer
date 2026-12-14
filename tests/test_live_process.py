import contextlib
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path

from tools.live_process import run_logged


class LiveProcessTests(unittest.TestCase):
    def run_child(self, code, timeout):
        with tempfile.TemporaryDirectory() as d:
            directory = Path(d)
            log = directory / 'child.log'
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                rc = run_logged([sys.executable, '-u', '-c', code], cwd=directory,
                                env=os.environ.copy(), log=log, timeout=timeout,
                                label='test case', heartbeat=0.05)
            return rc, output.getvalue(), log.read_text()

    def test_live_output_and_exit_code(self):
        rc, output, log = self.run_child('print("phase one", flush=True); raise SystemExit(7)', 2)
        self.assertEqual(rc, 7)
        self.assertIn('START test case', output)
        self.assertIn('phase one', output)
        self.assertEqual(log, 'phase one\n')
        self.assertIn('END test case rc=7', output)

    def test_heartbeat_timeout_and_partial_child_log(self):
        rc, output, log = self.run_child('import time; print("iteration 1", flush=True); time.sleep(20)', 2)
        self.assertEqual(rc, 124)
        self.assertIn('HEARTBEAT test case', output)
        self.assertIn('iteration 1', log)
        self.assertIn('END test case rc=124', output)


if __name__ == '__main__':
    unittest.main()
