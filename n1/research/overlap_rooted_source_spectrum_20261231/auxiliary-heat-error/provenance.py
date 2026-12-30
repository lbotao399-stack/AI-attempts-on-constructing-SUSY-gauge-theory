#!/usr/bin/env python3
"""Read-only exact pin and existing module-source provenance checks."""
from pathlib import Path
import subprocess
from hashlib import sha256
D=Path(__file__).resolve().parent
P=D.parents[1]; R=P/'candidate'; S=P/'step17-source-prep'
M='e6fcc9447fba0cee857f2867d992d46d0c959f77'
C='b7035a5e2169aeff0c66d78e148f1031c4b34e64'
def git(r,*args): return subprocess.check_output(['git','-C',str(r),*args])
paths={
'n1/research/native_referee_physical_packet106_20261230/ActualHeatPairCoefficient432.lean':
'4ad5971b26f9ca27c7b8df228ced6332930a0dec',
'n1/research/native_referee_physical_packet106_20261230/ActualSameSubtraction432.lean':
'33f2fd7c46e819d40a55aac3b9c41c2fc5a8958a',
'n1/research/overlap_adjoint_20261205/overlap_gram_heat_dec25.md':
'811a954fedcb13e86aaf8f6061994c41a71e7e8d',
'n1/research/overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md':
'861e6c03a5bd8857304e336f339076d1115f7b58',
'n1/research/overlap_adjoint_20261205/overlap_schedule_common_dec26.md':
'c07cdcd69795530093b3566ba10ce8640ca61923',
'n1/research/overlap_adjoint_20261205/overlap_bilinear_measured_contact_dec27.md':
'de558f8f22bb2a9fc66af3b17f275a7d124ea5a7'}
for path,want in paths.items():
    assert git(R,'rev-parse',f'{M}:{path}').decode().strip()==want
    if path.endswith('ActualHeatPairCoefficient432.lean'):
        assert git(R,'show',f'{M}:{path}')==(D/'ActualHeatPairCoefficient432.lean').read_bytes()
    print(path,want)
Y=P/'step16-prep/owner/project'
for name in ('Functional','Step02','Haar','Symmetry','Pfaffian'):
    path=f'formal/overlay/Paper/{name}.lean'
    raw=git(R,'show',f'{C}:{path}')
    cached=(Y/'Paper'/f'{name}.lean').read_bytes()
    if name=='Pfaffian':
        assert raw.startswith(b'import Mathlib\n\n')
        assert cached.split(b'\n\n',1)[1]==raw.split(b'\n\n',1)[1]
        assert all(s.startswith(b'import Mathlib.') for s in cached.split(b'\n\n',1)[0].splitlines())
        print('owner declarations identical, narrowed prior cached imports:',path)
    else:
        assert raw==cached
        print('owner byte identical:',path)
locks={
 'occupied-native':'0ce7f8e07e228d5baa440cd9e43678f2d772a8a09fe04f524dfb0da0eca89d07',
 'occupied-reference':'bfee3785102747d97a8086845b44fea7590a4f7a13257a0c7fc28ecba7e6eda2',
 'auxiliary-midpoint':'5ae128ffc12f423f86e405c98466543c9feb8026ee6493c6ddc79eaffb3c77d2'}
for folder,want in locks.items():
    root=S/folder
    assert sha256((root/'SOURCE_SHA256SUMS').read_bytes()).hexdigest()==want
    subprocess.run(['sha256sum','-c','SOURCE_SHA256SUMS'],cwd=root,check=True,stdout=subprocess.DEVNULL)
    print('prior source lock verified:',folder,want)
assert git(Y/'.lake/packages/mathlib','rev-parse','HEAD').decode().strip()=='81a5d257c8e410db227a6665ed08f64fea08e997'
assert (Y/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.32.0'
print('owner toolchain verified')
