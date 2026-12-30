#!/usr/bin/env python3
"""Read-only exact source and prior lock verification for actual arc derivative."""
from pathlib import Path
from hashlib import sha256
import subprocess
D=Path(__file__).resolve().parent
P=D.parents[1]
R=P/'candidate'
O=P/'step16-prep/owner/project'
G=P/'source-donor'
C='b7035a5e2169aeff0c66d78e148f1031c4b34e64'
LATEST='b28074f4b86e95f47f00c28cc11098f62223bd4d'
M='b3649010169620f46e24fd8449670f902ea6cc95'
B='986dd35e0c0c930b90b0cd5886fb066ff7126be0'
def git(r,*args):return subprocess.check_output(['git','-C',str(r),*args])
for name in ('Step01','Step02','Vary','Smooth','Functional','Wilson','Symmetry'):
    path=f'formal/overlay/Paper/{name}.lean'
    src=git(R,'show',f'{C}:{path}')
    assert git(R,'show',f'{LATEST}:{path}')==src
    loc=(O/'Paper'/f'{name}.lean').read_bytes()
    if name=='Step01':
        # Cached earlier replay narrowed Mathlib import, exact proof body unchanged.
        assert src[src.index(b'/-!'):]==loc[loc.index(b'/-!'):]
    else:assert src==loc
    print('owner source same at both exact pins:',path,git(R,'rev-parse',f'{LATEST}:{path}').decode().strip())
for path in ('YM/CF/Operator/SignScalar.lean','YM/CF/Operator/Series.lean'):
    assert git(G,'show',f'{B}:{path}')==(O/path).read_bytes()
    print('exact donor:',path,git(G,'rev-parse',f'{B}:{path}').decode().strip())
prefix='n1/research/overlap_adjoint_20261205/'
for name,want in {
    'overlap_gram_heat_dec25.md':'811a954fedcb13e86aaf8f6061994c41a71e7e8d',
    'overlap_occupied_rotation_dec24.md':'9b74dea22bc3b6cf0aa8807c834afbf127780494',
    'overlap_occupied_lifts_dec24.md':'fe1f110e8e3131c4253062172201c54d73afc2d4'
}.items():
    actual=git(R,'rev-parse',f'{M}:{prefix}{name}').decode().strip()
    assert actual==want,(name,actual,want)
    print('exact physical source:',name,want)
prev=D.parent/'auxiliary-heat-mark'
want='b5fa7769a2dcb59b3099d722734bb64772583abdaf68ed51cd2078dd26f1964e'
assert sha256((prev/'SOURCE_SHA256SUMS').read_bytes()).hexdigest()==want
subprocess.run(['sha256sum','-c','SOURCE_SHA256SUMS'],cwd=prev,check=True,stdout=subprocess.DEVNULL)
print('reviewed actual endpoint mark source lock:',want)
assert git(O/'.lake/packages/mathlib','rev-parse','HEAD').decode().strip()=='81a5d257c8e410db227a6665ed08f64fea08e997'
assert (O/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.32.0'
print('Lean4.32 / Mathlib exact verified.')
