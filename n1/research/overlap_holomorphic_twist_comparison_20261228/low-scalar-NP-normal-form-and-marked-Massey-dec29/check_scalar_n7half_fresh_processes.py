"""Same exact pinned Hodge rank test, a fresh process for each grade."""
from pathlib import Path
import subprocess
import sys
from hashlib import sha256
p=Path(__file__).resolve().with_name("hodge14.py")
assert sha256(p.read_bytes()).hexdigest()=="249f5b3834cf83759be600c57abf05274c1288b7f72db5c2732d00628aafd462"
expected={(14,7):[(127,91,36,127),(119,105,14,119),(15,15,0,15),(0,0,0,0)],
(16,9):[(78,71,7,78),(26,26,0,26),(0,0,0,0),(0,0,0,0)],
(18,11):[(9,9,0,9),(0,0,0,0),(0,0,0,0),(0,0,0,0)],(20,13):[(0,0,0,0)]*4}
for (N,r),rows in expected.items():
 code=f"""import importlib.util
sp=importlib.util.spec_from_file_location('hodge_pin',{str(p)!r})
h=importlib.util.module_from_spec(sp);sp.loader.exec_module(h)
assert [h.test({N},{r},b) for b in range(({N}-{r})//2+1)]=={rows!r}
print('PASS independent fresh grade',{N},{r})"""
 subprocess.run([sys.executable,"-I","-B","-c",code],check=True)
