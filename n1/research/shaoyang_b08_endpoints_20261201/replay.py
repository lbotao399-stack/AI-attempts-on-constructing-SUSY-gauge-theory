#!/usr/bin/env python3
"""Replay packet checks, verifying the immutable copied inputs first."""
from pathlib import Path
import hashlib,json,subprocess,sys
root=Path(__file__).resolve().parent
for rec in json.loads((root/'sources.json').read_text()):
 data=(root/rec['copy']).read_bytes()
 assert hashlib.sha256(data).hexdigest()==rec['sha256'], rec['copy']
 assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==rec['git_blob'], rec['copy']
checks=[('verify_projection.py','projection.json'),('inputs/verify_actual_margin_scope.py','upstream_margin.json'),('inputs/verify_complete_ward_clover_cancellation.py','upstream_full_clover.json')]
for script,receipt in checks:
 result=subprocess.run([sys.executable,'-I','-B',str(root/script)],capture_output=True,text=True,check=True)
 assert json.loads(result.stdout)==json.loads((root/'results'/receipt).read_text()), script
 print('PASS',script,'matches',receipt)
print('PASS all 9 copied source SHA256 and Git blob hashes; no Haar integration performed')
