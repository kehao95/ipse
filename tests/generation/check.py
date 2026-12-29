"""Public L2 cases and small independent oracles. Run with the network binary."""
from copy import deepcopy
from itertools import product
from pathlib import Path
from random import Random
import json
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from explore.generation import Limit, check, discover, replay, slice_question, snapshot

NETWORK = sys.argv.pop(1)
PAIRED, POSITIONS = (json.loads((HERE / s).read_text()) for s in ["paired.json", "positions.json"])


def structural(q):
    cert = discover(q)
    text = snapshot(q, cert)
    status, proof = replay(q, text)
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "evidence.ipse"
        path.write_text(text)
        subprocess.run([NETWORK, path], check=True, stdout=subprocess.PIPE)
    return status, proof


class Generation(unittest.TestCase):
    def test_single_path(self):
        q = dict(kind="path", states=["A","B","C"], goals=["B","A"], active=["seed"],
                 rules=[[[], "A", "seed"], [["A","A"], "B", None], [["B"], "C", None]])
        status, proof = structural(q)
        self.assertEqual(status, "reachable")
        self.assertEqual(proof, discover(q, 2))
        self.assertEqual(proof["log"], [[0,[]],[1,[0,0]]])
        with self.assertRaises(Limit):
            discover(q, 1)
        with self.assertRaises(ValueError):
            check(dict(q, active=[]), proof)
        self.assertEqual(structural(dict(q, active=[])), ("blocked", {"closed":[]}))
        with self.assertRaises(ValueError):
            check(q, {"closed":["A"]})

    def test_two_routes(self):
        q = dict(kind="reach", states=["A", "B", "C", "G"], goals=["G", "A"],
                 active=["start"], rules=[
                     [[], "A", "start"], [[], "B", "left"], [[], "C", "right"],
                     [["B"], "C", None], [["C"], "B", None], [["A","B","A"], "G", None]])
        status, proof = structural(q)
        self.assertEqual(status, "blocked")
        self.assertEqual(proof["goals"]["G"]["repairs"], [["left"], ["right"]])
        self.assertEqual(proof["goals"]["A"]["repairs"], [[]])
        image = snapshot(q, proof)
        with self.assertRaises(ValueError):
            replay(q, image.replace('"combine"', '"injected"', 1))
        with self.assertRaises(ValueError):
            replay(dict(q, active=["left"]), image)
        self.assertEqual(structural(dict(q, active=["left", "start"]))[0], "reachable")
        forged = deepcopy(proof)
        forged["log"][0][1].append(0)
        with self.assertRaises(ValueError):
            check(q, forged)
        forged = deepcopy(proof)
        forged["frontier"]["G"].pop()
        with self.assertRaises(ValueError):
            check(q, forged)
        q["rules"] = q["rules"][:1]+q["rules"][3:]
        self.assertEqual(structural(q)[1]["goals"]["G"]["repairs"], [])

    def test_slice(self):
        text = ('ipse1 network\nslice 3 "p"\nnode a\nnode b\nnode c\n'
                'edge 0 2 1 2 - "pair"\nopen\nend\n')
        q = slice_question(text, "p")
        self.assertEqual(structural(q)[1]["goals"]["J0"]["repairs"], [["J1","J2"]])

    def test_joint_conflict(self):
        status, cert = structural(POSITIONS)
        self.assertEqual(status, "constructed")
        self.assertEqual(cert["witness"], ["a"])
        cause, change = cert["rounds"][0]
        self.assertEqual(cause["split"], [["a","b"], ["c","d"]])
        self.assertEqual(change, {"word":["s"], "read":"o"})
        self.assertEqual(structural(dict(POSITIONS, active=[]))[1]["rounds"], [])
        for j in range(2):
            q = deepcopy(POSITIONS)
            del q["rules"][j]
            self.assertFalse(structural(q)[1]["rounds"])
        q = dict(POSITIONS, actions={})
        self.assertEqual(structural(q)[0], "excluded")
        change["word"].clear()
        with self.assertRaises(ValueError):
            check(POSITIONS, cert)

    def test_all_conflicts(self):
        q = dict(POSITIONS, kind="conflicts", offers={"first":[0,1,0,0],"last":[0,0,0,1]})
        del q["actions"]
        status, proof = structural(q)
        self.assertEqual(status, "sufficient")
        self.assertEqual(proof["clauses"], [{"when":["t"],"split":[["a","b"],["c","d"]]}])
        self.assertEqual(proof["options"], [["first"],["last"]])
        proof["options"].pop()
        with self.assertRaises(ValueError):
            check(q, proof)
        self.assertEqual(structural(dict(q, offers={}))[0], "excluded")
        self.assertEqual(structural(dict(q, active=[]))[1]["options"], [[]])
        # Both pairs must now be split independently.
        q.update(rules=[[[], "a", None], [["b"], None, None],
                        [[], "c", None], [["d"], None, None]], active=[])
        self.assertEqual(structural(q)[1]["options"], [["first","last"]])
        q["rules"].append([[], None, None])
        self.assertEqual(structural(q)[1]["clauses"], [{"when":[], "split":[]}])

    def test_two_letters(self):
        q = dict(kind="separate", states=list("abcd"), active=[],
                 rules=[[[], "a", None], [["b"], None, None]],
                 reads={"sense":[0,0,0,1]}, actions={"tick":list("cbdd")})
        self.assertEqual(structural(q)[1]["rounds"][0][1]["word"], ["tick", "tick"])
        q["actions"]["tick"] = list("cbcd")
        status, cert = structural(q)
        self.assertEqual(status, "excluded")
        cert["rounds"][-1][1]["closed"].remove(["c","b"])
        with self.assertRaises(ValueError):
            check(q, cert)

    def test_small_models(self):
        # All Boolean assignments on the full observable equivalence,
        # independent of the conflict finder and its initial partition.
        rng = Random(42)
        for n in [2, 3, 4, 5]:
            xs = list("abcde"[:n])
            for _ in range(30):
                actions = {op:rng.choices(xs, k=n) for op in ("p","q")}
                col = rng.choices([0,1], k=n)
                rows = [tuple(col)]
                for r in rows:
                    for a in actions.values():
                        pull = tuple(r[xs.index(y)] for y in a)
                        if pull not in rows:
                            rows.append(pull)
                classes = dict(zip(xs, zip(*rows)))
                rule = [[rng.sample(xs, rng.randrange(3)), rng.choice(xs+[None]), None]
                        for _ in range(5)]
                spec = dict(kind="separate", states=xs, active=[], rules=rule,
                            reads={"r":col}, actions=actions)
                possible = False
                labels = set(classes.values())
                for assignment in product([False,True], repeat=len(labels)):
                    values = dict(zip(labels, assignment))
                    model = {x for x in xs if values[classes[x]]}
                    if all(not model.issuperset(ins) or out in model for ins, out, _ in rule):
                        possible = True
                        break
                self.assertEqual(check(spec, discover(spec)) == "constructed", possible)

    def test_polynomial(self):
        status, cert = structural(PAIRED)
        self.assertEqual(status, "inductive")
        self.assertEqual(len(cert["basis"]), 3)
        self.assertEqual(cert["basis"][2], [["1",[0,0,1,0,0]], ["-1",[1,1,0,0,0]]])
        for g in PAIRED["goals"]:
            self.assertEqual(len(structural(dict(PAIRED, goals=[g]))[1]["basis"]), 2)
        for field in ["goals", "basis", "origins"]:
            forged = deepcopy(cert)
            forged[field].pop()
            with self.assertRaises(ValueError):
                check(PAIRED, forged)
        cert["steps"]["a"][0][2] = "3"
        with self.assertRaises(ValueError):
            check(PAIRED, cert)
        q = deepcopy(PAIRED)
        row = q["updates"]["a"]
        row[2] = ["+", row[2], 1]
        self.assertEqual(structural(q), ("refuted", {"violated":0, "word":["a","a"]}))

    def test_fraction_and_budget(self):
        q = dict(kind="polynomial", variables=["v"], initial=[0],
                 updates={"q":[["*", "v", "5/7"]]}, goals=["v"])
        self.assertEqual(structural(q)[1]["steps"]["q"], [["5/7"]])
        q["updates"]["q"] = [["*", "v", "v"]]
        with self.assertRaises(Limit):
            discover(q, 60)
        with self.assertRaises(Limit):
            discover(POSITIONS, 0)
        with self.assertRaises(ValueError):
            discover(dict(q, initial=[0.0]))

    def test_typed_sharing(self):
        k = lambda t: ["pair", ["cons",["a"], t], t]
        nil = ["nil"]
        q = dict(kind="pattern", uses=[k(nil), k(["cons",["a"], nil])],
                 signature={"pair":["L","L","P"], "cons":["A","L","L"], "a":["A"], "nil":["L"]})
        status, cert = structural(q)
        self.assertEqual(status, "instances-only")
        self.assertEqual(cert["template"], ["pair", ["cons",["a"],0],0])
        cert["columns"].append(cert["columns"][0])
        cert["template"][-1] = 1
        with self.assertRaises(ValueError):
            check(q, cert)
        q["uses"][0][-1] = ["a"]
        with self.assertRaises(ValueError):
            discover(q)


if __name__ == "__main__":
    unittest.main()
