#!/usr/bin/env python3
"""Check exact owner-source and latest main note bindings; read-only."""
from pathlib import Path
from hashlib import sha256
import subprocess

D=Path(__file__).resolve().parent
P=D.parents[1]
R=P/'candidate'
Y=P/'step16-prep/owner/project'
C='b7035a5e2169aeff0c66d78e148f1031c4b34e64'
M='e6fcc9447fba0cee857f2867d992d46d0c959f77'
def git(r,*args):
    return subprocess.check_output(['git','-C',str(r),*args])
def blob(pin,path):
    return git(R,'rev-parse',f'{pin}:{path}').decode().strip()
def shown(pin,path): return git(R,'show',f'{pin}:{path}')
owner={
 'Functional':('94efc3da320d6b8cc7790a6336668904fe9387a5',
 '56fb93f8f86fcdc1af08088fcce05e3eab4229b86750431ad59c0adbb76cf7b9'),
 'Step02':('05b9b49bd9aad357d41816d2670d6ebcc51a69f3',
 'e8d9f79e1cc56907f532994e799a9fbfd895d6a6e7991ef353282ebbf9d8ae66'),
 'Haar':('c0b9267002c7aca4bc0e401c58b13210d43b2e15',
 'f112d38fb9fee041196f5eba38e94565d68d3a9adde95da9972987097181eeaf'),
 'Target':('967fa99dc901bf0d66349b641fde1156cf62364c',
 '8f8d61b905d8a7671355fa6671b92d49b22a892fbf3e8b328190b4be9c08483d')}
for name,(b,h) in owner.items():
    path=f'formal/overlay/Paper/{name}.lean'
    raw=shown(C,path); cached=(Y/'Paper'/f'{name}.lean').read_bytes()
    assert blob(C,path)==b and sha256(raw).hexdigest()==h
    if name=='Target':
        assert sha256(cached).hexdigest()=='6fba44af1268e6e773f8ba45a0942e7cfe059ed6dae86b5761a6838415b78b27'
        old=b'/-- The lattice version of each field. With the constant `6` subtracted, the lattice expectation value of each\nbilinear is zero, so it does not mix with the unit operator (`Paper.step11`). -/'
        new=b'/-- The lattice version of each field. The constant `6` comes from the average over the auxiliary Gaussian field.\nWith it subtracted, the lattice expectation value of each bilinear is zero, for the periods and gauge fields of\n`Paper.step11`. -/'
        assert cached.count(old)==1 and cached.replace(old,new)==raw
    else: assert cached==raw
    print(f'owner {path} {b}', 'doc-comment-only cached delta' if name=='Target' else 'byte-identical')
notes={
 'native_referee_linear_gaussian_packet104_20261230/PR2089-actual-magnetic-Wilson-heat-complex-half-word-Gram-extension-referee-Step18-dec30.md':'ebb7561434f5b53aaaeb7e7ae27a390da251f86b',
 'native_referee_trajectory_sector_packet105_20261230/PR2089-actual-native-varying-midpoint-crossing-operator-source-for-Paper-Step18-dec30.md':'d5c16a21aa2af5498c02cf3479959ab43abbe5ff',
 'native_referee_physical_packet106_20261230/PR1639-b7035a5e-actual-Step18-inserted-half-word-comparison-and-diagonal-limits-dec30.md':'7cf9ea12965893ad567a26ca984cd55630f40892',
 'native_referee_physical_packet106_20261230/ActualHeatMidpoint432.lean':'c70006222bd3c535a29430ef2003c3c1c654e934',
 'native_referee_physical_packet106_20261230/ActualPhysicalThetaPhase432.lean':'02de1af039c2a21529aa90927f65015761593166'}
for path,b in notes.items():
    path='n1/research/'+path
    assert blob(M,path)==b
    print(f'latest main {path} {b}')
assert blob(C,'paper/main.tex')=='718cb8c4d8085a386eaae6eb8b9ccf0444e92845'
assert git(Y/'.lake/packages/mathlib','rev-parse','HEAD').decode().strip()=='81a5d257c8e410db227a6665ed08f64fea08e997'
assert (Y/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.32.0'
print('owner mathlib/Lean and manuscript pins verified.')
