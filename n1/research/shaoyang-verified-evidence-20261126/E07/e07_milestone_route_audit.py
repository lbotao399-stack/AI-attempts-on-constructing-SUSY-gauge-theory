"""Read-only replay against compact official ledger projection (no ledger writes)."""
from pathlib import Path
import json
R=Path(__file__).resolve().parent
data=json.loads((R/"e07-milestone-snapshot"/"ledger-projected.json").read_bytes())
assert data["assessed_main"]=="7c62ba71c9e4894236129c370281db5d34cac63b"
g={x["id"]:x for x in data["milestones"]}
assert sum(x["weight"] for x in g.values())==100
b=sum(x["weight"] for x in g.values() if x["status"]=="complete")
assert b==40

def missing(k, out):
    if g[k]["status"]=="complete" or k in out:return
    out.add(k)
    for x in g[k]["dependencies"]:missing(x,out)
def points(nodes):return sum(g[s]["weight"] for s in nodes)
def plan(roots):
    out=set()
    for k in roots:missing(k,out)
    return b+points(out),sorted(out)
for k in ("C18","E07","E08","E10","E09","E14","E15","E11","E12"):
    print(k,*plan([k]))
for k in (("B08","C18"),("B09","C17")):
    assert plan(k)[0]==50
    print("arithmetic +10 path",*plan(k))
print("baseline",b,"assessed",data["assessed_main"])
accepted={k for k,z in g.items() if z["status"]=="complete"}
layer={frozenset()}
for i in range(1,7):
    layer={closed|{k} for closed in layer for k,z in g.items()
           if k not in accepted and k not in closed and set(z["dependencies"]) <= accepted|closed}
    best=max(points(c) for c in layer)
    print("number added",i,"best accepted weight increase",best)
    if i<6: assert best<10
    else: assert best==11 and any(points(c)==10 for c in layer)
