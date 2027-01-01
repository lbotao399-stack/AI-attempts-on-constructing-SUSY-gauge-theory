#!/usr/bin/env python3
"""Exact read-only provenance for actual fine Wilson quartic and six-real-derivative grouped extension."""
from pathlib import Path
from hashlib import sha256
import subprocess
D=Path(__file__).resolve().parent
P=D.parents[1]
R=P/'candidate'; G=P/'source-donor'; O=P/'step16-prep/owner/project'
C='b7035a5e2169aeff0c66d78e148f1031c4b34e64'
LATEST='80c3aceb7149061e117278363512257c700404e8'
M='28d86ad380e5737c909bd41e167a694dd5b613c1'
B='986dd35e0c0c930b90b0cd5886fb066ff7126be0'
def git(r,*args):return subprocess.check_output(['git','-C',str(r),*args])
for name in ('Step02','Functional','Wilson','Symmetry'):
    path=f'formal/overlay/Paper/{name}.lean'
    src=git(R,'show',f'{C}:{path}')
    assert git(R,'show',f'{LATEST}:{path}')==src==(O/'Paper'/f'{name}.lean').read_bytes()
    print('owner exact same at both pins:',path,git(R,'rev-parse',f'{LATEST}:{path}').decode().strip())
# Step01 previous cached port narrows the Mathlib header ONLY; exact
# Pauli/adjoint definitions and proof body are byte-identical.
path='formal/overlay/Paper/Step01.lean'
orig=git(R,'show',f'{C}:{path}')
assert git(R,'show',f'{LATEST}:{path}')==orig
local=(O/'Paper/Step01.lean').read_bytes()
assert orig.startswith(b'import Mathlib\n')
assert local.split(b'\n\n',1)[1]==orig.split(b'\n\n',1)[1]
assert all(line.startswith(b'import Mathlib.') for line in local.split(b'\n\n',1)[0].splitlines())
print('Step01 exact body (narrow import-only cache header):',sha256(local).hexdigest())
for path in ('YM/CF/Lattice/Local.lean','YM/CF/Lattice/Frame.lean','YM/CF/Operator/Blocks.lean',
    'YM/CF/Operator/Gap.lean','YM/CF/Operator/Series.lean','YM/CF/Operator/Spectral.lean',
    'YM/Lattice/Site.lean'):
    assert git(G,'show',f'{B}:{path}')==(O/path).read_bytes()
    print('donor exact:',path,git(G,'rev-parse',f'{B}:{path}').decode().strip())
for name,want in {
    'overlap_gram_heat_dec25.md':'811a954fedcb13e86aaf8f6061994c41a71e7e8d',
    'overlap_occupied_rotation_dec24.md':'9b74dea22bc3b6cf0aa8807c834afbf127780494',
    'overlap_occupied_lifts_dec24.md':'fe1f110e8e3131c4253062172201c54d73afc2d4'
}.items():
    path=f'n1/research/overlap_adjoint_20261205/{name}'
    actual=git(R,'rev-parse',f'{M}:{path}').decode().strip()
    assert actual==want
    print('source exact:',path,want)
for name,want in {
    'PR1639-actual-local-heat-polynomial-shells-genuine-finite-reads-and-quadratic-scalar-source-dec30.md':'cae39445a9a57a209a7200aa4053d694a98b3a0e',
    'PR1639-actual-local-weak-chart-heat-scalar-force-with-arbitrary-regular-exterior-dec30.md':'9fd17c82da0e5cc94f6088dde035dd15d392c121',
    'PR1639-actual-regular-heat-repeated-labelled-derivative-rooted-count-dec30.md':'ceaa714ec462731263f8f0181952122fce1af0a1',
    'PR1639-actual-hard-two-mixed-first-link-heat-and-scalar-trace-tree-mark-dec30.md':'2bed55a029e251b12d6320fccec17709a513c20e',
    'PR1639-actual-regular-heat-resolvent-labelled-cycle-and-open-path-all-order-source-dec30.md':'eed88ccdceaf5d69fefcb01364f221782fb10c3e',
}.items():
    path=f'n1/research/native_referee_source_packet111_20261230/{name}'
    actual=git(R,'rev-parse',f'{M}:{path}').decode().strip()
    assert actual==want
    print('new crosswalk exact:',path,want)
for name,want in {
    'auxiliary-local-heat':'a84be34ad9d815b74de55705a9d407206f6e2ce4f231b03081bc84b3dfdf728c',
    'auxiliary-heat-mark':'b5fa7769a2dcb59b3099d722734bb64772583abdaf68ed51cd2078dd26f1964e',
    'auxiliary-boundary':'0a6b5e0ea37c1553a9b952bc377469bbfddbeba3bf5f5f9e45e60edc1f783503',
    'auxiliary-heat-radial':'1877d03a23091d64ca826a500558d306bc0ae3dd910cbb24e486b361ef3ebbf7',
    'auxiliary-heat-arc':'dede8e6b1ca862d3a88f5d4e847f4ad2246e675855a4ede30da43f40ebbdbf53',
}.items():
    path=D.parent/name
    assert sha256((path/'SOURCE_SHA256SUMS').read_bytes()).hexdigest()==want
    subprocess.run(['sha256sum','-c','SOURCE_SHA256SUMS'],cwd=path,check=True,stdout=subprocess.DEVNULL)
    print('reviewed source lock:',name,want)
assert git(O/'.lake/packages/mathlib','rev-parse','HEAD').decode().strip()=='81a5d257c8e410db227a6665ed08f64fea08e997'
assert (O/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.32.0'
print('Lean4.32 / Mathlib verified.')
