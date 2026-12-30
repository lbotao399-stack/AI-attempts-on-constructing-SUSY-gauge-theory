#!/usr/bin/env python3
"""Verify exact pinned owner source, donor and previously reviewed module locks."""
from hashlib import sha256
from pathlib import Path
import subprocess
D=Path(__file__).resolve().parent
P=D.parents[1]
R=P/'candidate'; G=P/'source-donor'; O=P/'step16-prep/owner/project'
C='b7035a5e2169aeff0c66d78e148f1031c4b34e64'
M='01a6a06991cdd06a54de250f7fea00e4fda47581'
B='986dd35e0c0c930b90b0cd5886fb066ff7126be0'
def git(r,*args): return subprocess.check_output(['git','-C',str(r),*args])
def check(r,rev,path,local):
    src=git(r,'show',f'{rev}:{path}')
    assert src==local.read_bytes(), (rev,path)
    print('exact source:',path,git(r,'rev-parse',f'{rev}:{path}').decode().strip())
for name in ('Step02','Functional','Symmetry','Wilson','Smooth','Vary'):
    check(R,C,f'formal/overlay/Paper/{name}.lean',O/'Paper'/f'{name}.lean')
# Owner Step01 was replayed earlier with its Mathlib umbrella import
# narrowed to the exact dependencies; body must remain byte-identical.
src=git(R,'show',f'{C}:formal/overlay/Paper/Step01.lean')
loc=(O/'Paper/Step01.lean').read_bytes()
assert src[src.index(b'/-!'):]==loc[loc.index(b'/-!'):]
print('Step01 body exact (Mathlib imports narrowed):',sha256(loc).hexdigest())
for path in ('YM/CF/Lattice/Local.lean','YM/CF/Lattice/Frame.lean','YM/CF/Operator/Blocks.lean','YM/CF/Operator/Gap.lean','YM/CF/Operator/Series.lean','YM/CF/Operator/Spectral.lean'):
    check(G,B,path,O/path)
assert git(R,'rev-parse',f'{M}:n1/research/overlap_adjoint_20261205/overlap_gram_heat_dec25.md').decode().strip()=='811a954fedcb13e86aaf8f6061994c41a71e7e8d'
for name,want in {
 'auxiliary-boundary':'0a6b5e0ea37c1553a9b952bc377469bbfddbeba3bf5f5f9e45e60edc1f783503',
 'auxiliary-local-heat':'a84be34ad9d815b74de55705a9d407206f6e2ce4f231b03081bc84b3dfdf728c'
}.items():
    path=D.parent/name
    assert sha256((path/'SOURCE_SHA256SUMS').read_bytes()).hexdigest()==want
    subprocess.run(['sha256sum','-c','SOURCE_SHA256SUMS'],cwd=path,check=True,stdout=subprocess.DEVNULL)
    print('prior reviewed source lock:',name,want)
assert git(O/'.lake/packages/mathlib','rev-parse','HEAD').decode().strip()=='81a5d257c8e410db227a6665ed08f64fea08e997'
assert (O/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.32.0'
print('Lean 4.32 and exact cached donor checked.')
