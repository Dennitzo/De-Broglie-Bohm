# -*- coding: utf-8 -*-
"""Gemeinsamer Pruefrahmen der Phasen 25 bis 29.

Jede Pruefung berechnet ihr Ergebnis; konstante Wahrheitswerte sind nicht vorgesehen.
Eine Gegenprobe wendet dieselbe Pruefung auf eine absichtlich falsche Variante an und
gilt als erkannt, wenn diese Variante die Pruefung NICHT besteht.
"""
import json
import time
from pathlib import Path

import sympy as sp


class Pruefung:
    def __init__(self, name):
        self.name = name
        self.t0 = time.time()
        self.results = []
        self.mutations = []

    def check(self, cid, description, ok, detail=""):
        ok = bool(ok)
        self.results.append(dict(id=cid, description=description, passed=ok, detail=str(detail)[:400]))
        print(("PASS " if ok else "FAIL ") + cid + ": " + description)
        return ok

    def mutation(self, cid, description, ok_of_wrong_variant, detail=""):
        detected = not bool(ok_of_wrong_variant)
        self.mutations.append(dict(id=cid, description=description, detected=detected, detail=str(detail)[:400]))
        print(("MUT-ERKANNT " if detected else "MUT-NICHT-ERKANNT ") + cid + ": " + description)
        return detected

    def finish(self):
        all_pass = all(r["passed"] for r in self.results) and all(m["detected"] for m in self.mutations) \
            and len(self.mutations) > 0
        out = dict(script=self.name, checks=len(self.results),
                   passed=sum(r["passed"] for r in self.results),
                   mutations=len(self.mutations),
                   mutations_detected=sum(m["detected"] for m in self.mutations),
                   all_pass=all_pass, runtime_s=round(time.time() - self.t0, 2),
                   results=self.results, mutation_results=self.mutations)
        Path(self.name + ".json").write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
        print(f"{self.name}: {out['passed']}/{out['checks']} Pruefungen, "
              f"{out['mutations_detected']}/{out['mutations']} Gegenproben erkannt, all_pass={all_pass}, "
              f"{out['runtime_s']} s")
        return all_pass


def is_zero(expr):
    """Exakte Nullpruefung: vereinfachen, ausmultiplizieren, Zaehler pruefen."""
    e = sp.simplify(sp.expand(expr))
    if e == 0:
        return True
    num = sp.numer(sp.together(sp.expand(e)))
    return sp.simplify(sp.expand(num)) == 0
