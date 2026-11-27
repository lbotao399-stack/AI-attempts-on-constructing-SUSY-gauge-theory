import json,sys
from pathlib import Path
from qualification import qualify
base,p,r,s=[Path(x).read_bytes() for x in sys.argv[1:]]
obj=json.loads(base)
bad=[(json.dumps(dict(obj,proposal=["1","1","0","0"])).encode(),p,r,s),(json.dumps(dict(obj,uniform="1")).encode(),p,r,s),(json.dumps(dict(obj,uniform="0.6")).encode(),p,r,s),(json.dumps(dict(obj,mass_exact="0")).encode(),p,r,s),(base,p,r+b"x",s),(base,p,r,s+b"x"),(base,json.dumps(dict(json.loads(p),orientation=-1)).encode(),r,s)]
for a in bad:
 try:qualify(*a)
 except ValueError:pass
 else:raise AssertionError("bad qualification passed")
print("7 hard refusals including optimized interpreter")
