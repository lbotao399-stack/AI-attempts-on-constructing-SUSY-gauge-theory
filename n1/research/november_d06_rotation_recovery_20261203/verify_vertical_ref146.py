"""Independent finite algebra/sign and variable-box constant guards, no Wilson-theory simulation."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha1
from sys import argv
from random import Random
from math import isqrt
from sympy import Matrix, I, Rational as R, eye, simplify
rng=Random(146039)
base=Path(__file__).resolve().parent.parent
here=Path(__file__).resolve().parent
if len(argv)>2: raise SystemExit('usage: verify_vertical_ref146.py [original-source-directory]')
if len(argv)==2:
    roots=[Path(argv[1]).resolve()]
else:
    roots=[here,base/'n1/research/november_d06_rotation_recovery_20261203',
           base/'r145_lanes/input/n1/research/november_d06_rotation_recovery_20261203',base/'r145_packet']
pins={'low_horizontal144.md':'3390c390214f11404eaee6e39cdd95004bf2d95b',
      'weighted_vertical_band144.md':'c7207a85f39d795c2b28670874f046c64ea46e1c',
      'projector_derivative144.md':'c099ccfe9e32d06eb41ca86194e72380ab67cfb1',
      'cartan_horizontal145.md':'7e16a535d0773e3d22df6c7a49f3956f0e7a979f',
      'gauge_neutral_jets145.md':'6dd861d5d6ed5cc500a8f1f56d991f064df88a90'}
for k,id in pins.items():
    data=next(r/k for r in roots if (r/k).is_file()).read_bytes()
    assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==id,k
nmat=wrong=0
for i in range(1,6):
    V=Matrix([[i+5,1+I],[1-I,i+9]])
    M=Matrix([[i,I],[-I,2], [0,0]])
    # Basic exact direction is the third coordinate; first two mix nontrivially.
    B=Matrix([[3,1-I,0],[1+I,4,0],[0,0,2]])+M*V.inv()*M.H
    H=B.row_join(M).col_join(M.H.row_join(V)).applyfunc(simplify); B=B.applyfunc(simplify)
    assert all(simplify(H[:j,:j].det())>0 for j in range(1,6))
    f=Matrix([1-I,i+I,1+2*I]); g=Matrix([I,i-2])
    q=f.col_join(g)
    for z in (R(1,7),1+I,2-2*I,-1+3*I):
        U=(V+z*eye(2)).inv(); S=B+z*eye(3)-M*U*M.H
        # Both complex vertex dressings use U(z); the left vector adjoint uses U(conj(z)).
        r=f-M*U*g; l=f.H-g.H*U*M.H
        u=S.inv()*r
        y=u.col_join(U*(g-M.H*u))
        assert (H+z*eye(5))*y==q or ((H+z*eye(5))*y-q).applyfunc(simplify).is_zero_matrix
        assert simplify((q.H*y-l*u-g.H*U*g)[0])==0
        assert (M.H*Matrix([0,0,1])).is_zero_matrix
        assert simplify(((S.inv()*Matrix([0,0,1]))[2])-1/(2+z))==0
        if simplify(((l-r.H)*u)[0])!=0: wrong+=1
        nmat+=1
assert wrong>=10
nb=0
for beta in (16,32,64,128,256,512,1024):
    # Here m counts pin pairs directly. Absorb all geometric constants in independent modeled C.
    for C in (2,9,37):
        for Lam in (1,beta**2,beta**3,beta**4, beta**5*(1+beta.bit_length())**4):
            m=(128*C)*(beta**2+(Lam+beta-1)//beta)
            J=m//(32*C)
            p=C*(Q(Lam,beta*m)+Q(beta**2+J**2,m*m))
            assert 0<p<Q(1,2)
            assert J>=beta**2 and 2*beta**2<=m
            # Ell^4~m. No power of N required.
            ell=isqrt(isqrt(m))+1
            assert m<=ell**4<=16*m
            assert (beta+ell**2)**2<=2*(beta**2+16*m)
            nb+=1
ng=0
for nj in range(1,18):
 for h in (2,4,16,64):
    # Orthogonal dyadic band graph estimate, in rational variables for h_j^(1/2) and ||H_b b_j||.
    a=[Q(rng.randrange(0,100),1+rng.randrange(1,100)) for _ in range(nj)]
    assert sum(a)**2<=nj*sum(x*x for x in a)
    # one band: lambda in [s,2s] implies sqrt(2s)*||H_b^1/2 b|| <= sqrt(2)||H_b b||
    weights=[Q(1+rng.randrange(40),1+rng.randrange(50)) for _ in range(6)]
    eig=[Q(h,rng.randrange(1,8))+h for _ in weights]
    assert 2*h*sum(x*c for x,c in zip(eig,weights))<=2*sum(x*x*c for x,c in zip(eig,weights))
    ng+=1
print(f'{len(pins)} source pins; {nmat} exact complex 3+2 Schur systems; {wrong} mismatched one-sided conjugate counterguards; {nb} variable-box rungs/scales; {ng} dyadic graph tests')
