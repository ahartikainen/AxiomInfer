"""Routing integrity, not theorem checking or certification."""
import json
from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[1]


def read_json(path):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


class AgentPacketTests(unittest.TestCase):
    def setUp(self):
        self.plan = read_json("research/agent-work/packets.json")
        self.worklist = read_json("verification/round93/l4-worklist.json")
        self.packets = self.plan["packets"]

    def test_identity_dependencies_and_priority(self):
        packets = {p["id"]: p for p in self.packets}
        self.assertEqual(len(packets), len(self.packets))
        self.assertTrue(packets)
        visited, active = set(), set()

        def visit(packet_id):
            self.assertIn(packet_id, packets)
            self.assertNotIn(packet_id, active, "cyclic routing dependency")
            if packet_id in visited:
                return
            active.add(packet_id)
            for dep in packets[packet_id]["requires"]:
                visit(dep)
            active.remove(packet_id)
            visited.add(packet_id)

        for packet in self.packets:
            visit(packet["id"])
            self.assertIn(packet["priority"], {"now", "next", "parallel", "later"})
            self.assertTrue(packet["deliverables"])
            self.assertTrue(packet["remaining_boundary"])
            self.assertNotIn("status", packet, "status belongs to the live registries")
        self.assertTrue(any(p["priority"] == "now" for p in self.packets))

    def test_paths_exist(self):
        paths = set(self.plan["authority"].values())
        paths.update(path for p in self.packets for path in p["sources"])
        for path in sorted(paths):
            with self.subTest(path=path):
                self.assertTrue((ROOT / path).exists())

    def test_all_current_obligations_and_acceptance_cases_are_routable(self):
        expected_obligations = {o["id"] for o in self.worklist["major_obligations"]}
        expected_cases = {c["id"] for c in self.worklist["acceptance_specs"]}
        obligations = {o for p in self.packets for o in p["obligations"]}
        cases = {c for p in self.packets for c in p["acceptance_cases"]}
        self.assertEqual(obligations, expected_obligations)
        self.assertEqual(cases, expected_cases)
        unrouted = [
            gate["id"]
            for gate in self.worklist["gate_tasks"]
            if not obligations.intersection(gate["obligations"])
        ]
        self.assertEqual(unrouted, [], "unrouted gate; update the work packets")
        # This validates navigation coverage only, never any gate's status.


if __name__ == "__main__":
    unittest.main()
