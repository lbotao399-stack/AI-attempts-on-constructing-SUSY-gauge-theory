#!/usr/bin/env python3
"""Link unchanged mathlib objects, leaving two leaf module paths local.
No source or shared build file is edited, no copies of mathlib trees."""
from pathlib import Path
import sys
source=Path(sys.argv[1]).resolve()/'Mathlib'
dest=Path(sys.argv[2]).resolve()/'Mathlib'
for rel in ['Topology/Algebra/Module','Analysis/InnerProductSpace']:
    (dest/rel).mkdir(parents=True,exist_ok=True)
def link(a,b):
    b.mkdir(parents=True,exist_ok=True)
    for p in a.iterdir():
        q=b/p.name
        if q.is_symlink():
            assert q.resolve()==p.resolve(),("stale link",q)
        elif q.is_dir() and p.is_dir():
            link(p,q)
        elif not q.exists():
            q.symlink_to(p,target_is_directory=p.is_dir())
        else:
            raise RuntimeError(f"unexpected non-link overlay collision {q}")
link(source,dest)
