#!/usr/bin/env python3
"""Read-only exact actual owner and November donor source verification."""
from pathlib import Path
from hashlib import sha256
import subprocess
D=Path(__file__).resolve().parent
P=D.parents[1]
R=P/'candidate'; G=P/'source-donor'; Y=P/'step16-prep/owner/project'
M='e6fcc9447fba0cee857f2867d992d46d0c959f77'
C='b7035a5e2169aeff0c66d78e148f1031c4b34e64'
B='986dd35e0c0c930b90b0cd5886fb066ff7126be0'
def git(r,*args): return subprocess.check_output(['git','-C',str(r),*args])
def blob(r,pin,path): return git(r,'rev-parse',f'{pin}:{path}').decode().strip()
for path,want in {
 'YM/CF/Lattice/Local.lean':'26fdb72e7f23ce04b9faf07b8f989fa47b42e131',
 'YM/CF/Operator/Spectral.lean':'6efebfffbea3599ef44b41a85ee0adb750157b4a',
 'YM/CF/Operator/Blocks.lean':'58c836d6bac34bdc4feb1f38c286475e1a0c8614',
 'YM/CF/Lattice/Frame.lean':'e422816d1e2a14c432510e05d4921517252b0fbc',
 'YM/CF/Operator/Series.lean':'1b15fc0b5224a50fdef22230ab250d9506651ff4',
 'YM/Lattice/Site.lean':'8f1fbf59a4036a3796f600b3023f8a3c27f0d6b0',
 'YM/Push/FREE_RESOLVENT/Torus.lean':'ce813b4e87424706a1226166514ea8fc3f01b2eb'}.items():
    assert blob(G,B,path)==want
    assert git(G,'show',f'{B}:{path}')==(Y/path).read_bytes()
    print('November donor exact:',path,want)
for name in ('Step02','Symmetry','Functional','Haar'):
    path=f'formal/overlay/Paper/{name}.lean'
    assert git(R,'show',f'{C}:{path}')==(Y/'Paper'/f'{name}.lean').read_bytes()
    print('owner exact:',path,blob(R,C,path))
# Prior Target cached comment-only delta and Pfaffian import-header delta
# are verified in the linked boundary and heat-error locks.
assert blob(R,M,'n1/research/overlap_adjoint_20261205/overlap_gram_heat_dec25.md')=='811a954fedcb13e86aaf8f6061994c41a71e7e8d'
for folder,want in {
 'auxiliary-heat-error':'9bb0dacd86b2c21333772b455ff4617f02d97a754601b569c4d4ad5b66650650',
 'occupied-native':'0ce7f8e07e228d5baa440cd9e43678f2d772a8a09fe04f524dfb0da0eca89d07',
 'occupied-reference':'bfee3785102747d97a8086845b44fea7590a4f7a13257a0c7fc28ecba7e6eda2'}.items():
    path=D.parent/folder
    assert sha256((path/'SOURCE_SHA256SUMS').read_bytes()).hexdigest()==want
    subprocess.run(['sha256sum','-c','SOURCE_SHA256SUMS'],cwd=path,check=True,stdout=subprocess.DEVNULL)
    print('prior reviewed lock:',folder,want)
assert git(Y/'.lake/packages/mathlib','rev-parse','HEAD').decode().strip()=='81a5d257c8e410db227a6665ed08f64fea08e997'
assert (Y/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.32.0'
print('Pinned cached Lean 4.32/Mathlib and donor scopes verified.')
