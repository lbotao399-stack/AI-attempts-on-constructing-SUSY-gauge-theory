import check as ck
from fractions import Fraction as F
from math import isqrt
import numpy as np,json
N=18;V=N**3;eta=F(1,1259712);a=1-eta
def roots(x,bits=120):
    y=x*2**(2*bits); n=isqrt(y.numerator//y.denominator)
    return F(n,2**bits), F(n+1,2**bits)
sl,su=roots(F(6))
b=(sl/108,su/108)
def atanJ(q,J=64):
    x=F(1,q); s=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(J+1))
    err=x**(2*J+3)/(2*J+3)
    return s-err,s
al,ah=atanJ(5);bl,bh=atanJ(239)
pi=(16*al-4*bh,16*ah-4*bl)
z=(pi[0]/N)**2/F(2)-(pi[1]/N)**4/F(24)
gap=z-eta
sub_gap=roots(eta**2+2*a*z)[0]
assert gap>F('.01519') and sub_gap>F('.1743')
def ngap(h):
    u=2*h/N
    return u*u/2-u**4/24-eta
assert ngap(F(1,64))>F('0.0000007')
Y=ck.Y_saved.reshape(N,V,4,3,2)
v=ck.w.BIVECTOR[3,2,:].conj()
s0=int(np.flatnonzero(v)[0]);assert s0==2 and np.count_nonzero(v)==1
g=ck.w.G5[:,s0]*v[s0];s1=int(np.flatnonzero(g)[0]);assert s1<2 and np.count_nonzero(g)==1
info=[]
for j,(spin,phase,step) in enumerate([(s0,v[s0],1),(s1,g[s1],-1)]):
    entries=Y[:,:,spin,2,j]*phase.conjugate()
    assert np.max(np.abs(entries.imag))==0
    assert np.count_nonzero(Y[:,:,:spin,:,j])==0 and np.count_nonzero(Y[:,:,spin+1:,:,j])==0
    assert np.count_nonzero(Y[:,:,spin,:2,j])==0
    entries=entries.real
    lo=[F(float(x)) for x in entries.min(axis=1)]
    hi=[F(float(x)) for x in entries.max(axis=1)]
    ref=[F(float(x)) for x in entries[:,0]]
    eps2=0;spread2=0
    for t in range(N):
        i=t+step
        sign=-1 if i<0 or i>=N else 1
        raw=a*ref[t]-sign*ref[i%N]
        er=max(abs(raw-b[0]),abs(raw-b[1])) if t==0 else abs(raw)
        eps2+=er**2
        spread2+=max(abs(lo[t]-ref[t]),abs(hi[t]-ref[t]))**2
    refe=roots(V*eps2)[1]
    spread=roots(V*spread2)[1]
    # For physical exact D, ||D||<=|4+m|+8<12.
    whole=refe+12*spread
    info.append((lo,hi,refe,spread,whole))
R0,R1=(t[4] for t in info)
assert R0<F('1e-13') and R1<F('1e-13')
def mul(B,L,H):
    v=[x*y for x in B for y in (L,H)]
    return min(v),max(v)
out={}
for t,k in ck.r.items():
    s=-1 if t==5 else 1
    p,q=(mul(b,a[0][t],a[1][t]) for a in info)
    poss=[s*V*(x-y)/2 for x in q for y in p]
    ts=F(k['raw'])
    # Uses original rigorous gap and exact sink ||b_t||=sqrt(3)<2.
    rbound=max(abs(ts-min(poss)),abs(ts-max(poss)))+(R0+R1)/gap
    assert rbound<F('4e-14')
    simple=((rbound*10**24).__ceil__(),10**24)
    out[t]=dict(native_reported=k['raw'],verified_abs_error_upper=float(F(*simple)),exact_bound_outward=str(F(*simple)))
def pp(i):return {"ref_residual_upper":float(i[2]),"spatial_spread_upper":float(i[3]),"full_ideal_operator_residual_upper":float(i[4])}
print(json.dumps(dict(two_rhs=[pp(i) for i in info],exact_AP_accretivity_lower=float(gap),neutral_source_singular_lower=float(sub_gap),general_h_1_over_64_gap_lower=float(ngap(F(1,64))),verified_native_mark_error=out,floating_residual_not_used_in_certificate=True,global_field_gap_claim=False),indent=2))
