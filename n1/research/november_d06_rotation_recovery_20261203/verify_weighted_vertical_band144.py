"""R144 finite algebra and bad-set controls only; no sampling of continuum fields."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha1
from itertools import product
import sys
here=Path(__file__).resolve().parent
d=(Path(sys.argv[1]) if len(sys.argv)>1 else here if (here/'shell138.md').is_file()
   else here.parent/'r143_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203')
for name,expected in [('clip_entropy134.md','910b34a068585baa255d1135b4571d86ac7204f4'),('shell138.md','6bf754a651082b9ff57b44d850b4f1259549b767'),('gauss_ward143.md','02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4'),('hodge_static142.md','8c3c379bef44cd5e3f5e801d45583a260f5b7e80')]:
    b=(d/name).read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==expected
def dot(x,y): return sum(i*j for i,j in zip(x,y))
def sq(x): return dot(x,x)
def mat(A,x): return tuple(dot(r,x) for r in A)
# True two-dimensional invariant low subspace of a rational symmetric finite
# selfadjoint block model. Bad coordinate compression is exactly θ² I on it;
# λE bound uses both y and Hy in the band. χ need not respect that band.
cnt=0
for k,t in product(range(2,12),range(1,6)):
    a=Q(k*k-1,k*k+1); b=Q(2*k,k*k+1); assert a*a+b*b==1
    c=Q(t*t-1,t*t+1); e=Q(2*t,t*t+1)
    C=((c,-e),(e,c)); lowvals=(Q(1,5),Q(4,5)); lm=max(lowvals)
    A=[[sum(C[i][s]*lowvals[s]*C[j][s] for s in range(2)) for j in range(2)] for i in range(2)]
    for x in ((1,0),(0,1),(1,2),(-2,3),(2,2),(0,0)):
        y=tuple(a*Q(i) for i in x)+tuple(b*Q(i) for i in x)
        Ax=mat(A,x); Hy=tuple(a*i for i in Ax)+tuple(b*i for i in Ax)
        assert sq(y)==sq(x) and sq(Hy)<=lm*lm*sq(y)
        assert sq(y[2:])==b*b*sq(y) and sq(Hy[2:])==b*b*sq(Hy)
        assert abs(dot(y[2:],Hy[2:]))<=lm*b*b*sq(y)
        cnt+=1
# Finite weighted covariant Weitzenboeck identity: integrate by parts on a
# metric connection graph, potential may be pointwise indefinite ≥−β, finite
# penalty is nonnegative multiplication. Exact IMS error uses the transported
# edge scalar product, so no assumption on componentwise positivity.
ims=0
for g in ((0,-1,1,0),(1,0,0,1),(-1,0,0,-1)):
    R=(g[:2],g[2:])
    for x,y,c,h,p in product(((1,2),(-3,1)),((2,1),(0,-2)),(Q(0),Q(2,5),Q(1)),(Q(0),Q(3,4),Q(1)),(-2,1,4)):
        u=mat(R,x); z=tuple(u[i]-y[i] for i in range(2))
        grad=tuple(c*u[i]-h*y[i] for i in range(2))
        gtest=tuple(c*c*u[i]-h*h*y[i] for i in range(2))
        form=dot(z,gtest)+p*(c*c*sq(x)+h*h*sq(y))
        assert form==sq(grad) -(c-h)**2*dot(u,y)+p*(c*c*sq(x)+h*h*sq(y))
        assert sq(grad)<=form+2*(c*c*sq(x)+h*h*sq(y))+(c-h)**2*(sq(x)+sq(y))/2
        ims+=1
# m=b^2, d^-1 proportional b, λ<=1. Every rung's constant is UNIFORM in
# J. A finite lower bound N^-p with dyadic model N=2^b is exceeded at scale.
nsteps=0
for b in (8,16,32,64,128):
    m=b*b; J=b; q=Q(1,b*m)+Q(b*b+J*J,m*m)
    assert q<=Q(3,b*b)<1
    E=[Q(1)]  # last event probability; arbitrary smaller intermediates allowed
    for i in range(J): E.append((q if i%2 else q*Q(3,4))*E[-1])
    assert E[-1]<=q**J
    for p in range(1,2*b.bit_length()-4):
        if Q(3,b*b)<=Q(1,2**p): assert E[-1]<=Q(1,2**(b*p))
    nsteps+=J
# Exact logarithmic arithmetic for the extreme-volume tail in terms of powers
# of 2. No floating overflow or finite cutoff on s is used by the analytic proof.
layers=0
for n,c,cost in product((8,16,32),(1,2,5),(1,4,13)):
    V=n**4; B=2+4*cost//c
    for j in range(B,4*B+3):
        assert 2*cost*V-c*j*V<=-Q(c*j*V,2)
        for p in (1,2,4,8):
            g=Q(c*V,2); assert g>p
            # dyadic integral tail bounded by geometric first term times constant.
            ratio=Q(1,2)**int(g-p)
            assert 1/(1-ratio)<=2
            layers+=1
print('4 genuine source pins;',cnt,'invariant band masked pairings;',ims,'rational covariant IMS/positive-penalty guards;',nsteps,'nested odds rungs;',layers,'extreme-tail/inverse-layer guards.')
