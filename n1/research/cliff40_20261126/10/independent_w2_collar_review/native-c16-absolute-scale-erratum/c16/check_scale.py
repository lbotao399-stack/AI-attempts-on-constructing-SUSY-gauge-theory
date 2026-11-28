"""Audit number of primitive 1/256 kernel banks, distinct from error factors."""
import argparse
from pathlib import Path
from hashlib import sha256

def audit(path):
    it=iter(path.read_text().split())
    n,sites,ring=(int(next(it)) for _ in range(3))
    for _ in range(4*n): next(it)
    parent=boundary=0
    for _ in range(sites):
        par,leg,_,_=(int(next(it)) for _ in range(4))
        parent+=int(par>=0)
        boundary+=int(leg>=0)
        if leg<0:
            _,_,_,nf=(int(next(it)) for _ in range(4))
            for _ in range(4*nf): next(it)
    cyc=[int(next(it)) for _ in range(ring)]
    assert len(set(cyc))==ring
    assert (sites,ring,parent,boundary)==(48,11,37,4)
    assert parent+ring==48
    print(n, "physical kernel edges", parent+ring,"parent",parent,"ring",ring,
          "included boundary",boundary,"input sha",sha256(path.read_bytes()).hexdigest())

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path,nargs="+")
    a=p.parse_args()
    for x in a.input: audit(x)
