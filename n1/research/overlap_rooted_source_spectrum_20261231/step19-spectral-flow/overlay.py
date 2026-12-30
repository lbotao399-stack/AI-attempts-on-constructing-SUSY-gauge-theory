from pathlib import Path
import sys
src=Path(sys.argv[1]).absolute()/'Mathlib'
dst=Path(sys.argv[2]).absolute()/'Mathlib'
for m in Path(sys.argv[3]).read_text().splitlines():
    (dst / Path(m).relative_to('Mathlib').parent).mkdir(parents=True,exist_ok=True)
def link(a,b):
    b.mkdir(parents=True,exist_ok=True)
    for p in a.iterdir():
        q=b/p.name
        if q.is_symlink():assert q.resolve()==p.resolve()
        elif q.is_dir() and p.is_dir():link(p,q)
        elif not q.exists():q.symlink_to(p.resolve(),target_is_directory=p.is_dir())
        else:raise RuntimeError(q)
link(src,dst)
