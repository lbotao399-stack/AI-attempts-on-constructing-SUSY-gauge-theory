import json,tempfile,shutil,subprocess,sys,os
from pathlib import Path
from hashlib import sha256
p=Path('ifa34-b130-12mark-xcap/manifest.json');m=json.loads(p.read_text())
with tempfile.TemporaryDirectory(prefix='susy-c16-manifest-test.') as tmp:
 dest=Path(tmp)
 for o in m['cold_source_inputs']+m['generated_new_packet']:
  n=Path(o['path']);assert sha256(n.read_bytes()).hexdigest()==o['sha256']
  (dest/n).parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(n,dest/n)
 env={**os.environ,'PYTHONPATH':'.'}
 out=subprocess.check_output([sys.executable,'ifa34-b130-12mark-xcap/check.py'],cwd=dest,env=env)
 orig=Path('ifa34-b130-12mark-xcap/receipt.json').read_bytes()
 assert out==orig
 print('fresh manifest-only directory: all hashes verified; leaf replay byte-identical',sha256(out).hexdigest())
