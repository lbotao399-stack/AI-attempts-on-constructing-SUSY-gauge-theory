import argparse,hashlib,importlib.util,json,sys
from pathlib import Path
import numpy as np
a=argparse.ArgumentParser()
a.add_argument('--native-dir',type=Path,required=True)
p=a.parse_args()
pins={
'hermitian.py':'3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013',
'wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e',
'ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'}
from types import ModuleType
for name,h in pins.items():
    file=p.native_dir/name; b=file.read_bytes()
    assert hashlib.sha256(b).hexdigest()==h
    m=ModuleType(file.stem); assert file.stem not in sys.modules
    sys.modules[file.stem]=m;exec(compile(b,str(file),'exec'),m.__dict__)
import ward_sample as w
import wilson_gauge as wg
nz=np.count_nonzero(w.PROJECTORS,axis=(1,2)).tolist()
assert nz==[2,2,8,8,8,8,8,8]
active_input=np.count_nonzero(np.any(w.PROJECTORS!=0,axis=1),axis=1).tolist()
assert active_input==[2,2,4,4,4,4,4,4]
assert all(np.array_equal(w.G5@g@w.G5,-g) for g in w.GAMMA)
assert np.array_equal(w.G5@w.G5,np.eye(4))
def dims(n,R=12):
    v=n**4; d=12*v; nnz=(sum(nz)*9+12)*v
    assert nnz<2**31 and d<2**31
    return dict(V=v,full_dim=d,even_dense_bytes=16*(d//2)**2,
        scalar_CSR_upper_nnz=nnz,scalar_CSR_c16_i32_bytes=20*nnz+4*(d+1),
        raw_quaternions_f64_bytes=128*v,
        raw_plus_forward_adjoint_f64_bytes=(128+288)*v,
        f64_forward_adjoint_only_bytes=288*v,
        both_direction_adjoint_f64_bytes=576*v,
        both_direction_neighbor_i32_bytes=32*v,
        input_output_c128_block_R12_bytes=32*d*R,
        exact_origin_rhs_width=R,color_coefficient_complex_terms_one_block=252*v*R,
        projector_coefficient_complex_terms_one_block=156*v*R,
        mass_diag_complex_terms_one_block=12*v*R,
        antiperiodic_forward_base_count=n**3)
# Native adjoint negative test on a deterministic anti-periodic trial, no factor/solve.
N=4; G=wg.geometry(N)
u=wg.initial(N,np.random.default_rng(73),True)
f,r=w.shifts(u,G)
X=gX=np.random.default_rng(45).normal(size=(N**4,4,3,2))
Y=np.random.default_rng(46).normal(size=X.shape)+1j*np.random.default_rng(47).normal(size=X.shape)
phase=np.flatnonzero(G[0][:,0]==N-1)
assert np.allclose(r[0,phase],-wg.adjoint(u)[phase,0],rtol=0,atol=0)
assert np.array_equal(r[1],r[0,G[2][:,0]].transpose(0,2,1))
g5=lambda b:np.einsum('ab,xbic->xaic',w.G5,b)
Hx=w.hop(X.astype(complex),f,r); HdY=g5(w.hop(g5(Y),f,r))
d=abs(np.vdot(Y,Hx)-np.vdot(HdY,X))
assert d<1e-11
print(json.dumps(dict(status='PASS',scope='no solve, geometric counts not speed measurements',spin_projector_nonzeros=nz,
    spin_input_by_hop=active_input,synthetic_native_adjoint_error=float(d),native_sources_sha256=pins,scales={n:dims(n) for n in (12,24)}),indent=2))

