"""One real SU(2) Wilson link, six fixed incident staples, exact Haar moments.

This is a conditional gauge/plaquette calibration, not a Ward or global integrator.
"""
from fractions import Fraction as F
from math import comb, factorial
import hashlib, json, time
from check_fine_ward_cubature import convolve, six_staples, relative_error

def poly(beta,J):
    # W_J(q)=sum_j beta^j (1+q)^j/j!: the omitted exp(-2 beta) is common.
    return [sum((beta**j*comb(j,i)/factorial(j) for j in range(i,J+1)),F(0)) for i in range(J+1)]

def power(p,k):
    out=[F(1)]
    for _ in range(k): out=convolve(out,p)
    return out

def moments(p,q):
    # R[a,b] = E[x^(2a) y^(2b)] on the same S^3 (NOT independent).
    # R[a+1,b]/R[a,b]=(a+1/2)/(a+b+2), similarly for b.
    q0=q1x=q2x=q2y=F(0)
    base=F(1)
    for b in range((len(q)+1)//2):
        v=base*q[2*b]
        for a in range((len(p)+1)//2+1):
            if 2*a<len(p):
                q0+=p[2*a]*v
                q2y+=p[2*a]*v*F(2*b+1,2*(a+b+2))
            if 2*a>=1 and 2*a-1<len(p): q1x+=p[2*a-1]*v
            if 2*a>=2 and 2*a-2<len(p): q2x+=p[2*a-2]*v
            v*=F(2*a+1,2*(a+b+2))
        base*=F(2*b+1,2*(b+2))
    # Y is original normalized fundamental price of one identity-direction face.
    return q0,q0-q1x,q0-2*q1x+q2x,q2x,q2y

def actual_incident_traces(x,y,N=6):
    # Enumerate literal periodic oriented plaquettes sharing U_mu(a), mu=0.
    a=(0,0,0,0); mu=0
    def shift(z,v,k=1):
        return tuple((z[i]+(k if i==v else 0))%N for i in range(4))
    ident=(F(1),F(0))
    # Computation in the closed real/i quaternion plane; two coordinates.
    links={(a,mu):(x,y)}
    links.update({(shift(a,nu),mu):(F(0),F(1)) for nu in (1,2,3)})
    def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1])
    def link(z,v,reverse=False):
        u=links.get((z,v),ident)
        return (u[0],-u[1]) if reverse else u
    def trace(z,nu):
        u=mul(link(z,mu),link(shift(z,mu),nu))
        u=mul(u,link(shift(z,nu),mu,True))
        return mul(u,link(z,nu,True))[0]
    return [trace(shift(a,nu,-1),nu) for nu in (1,2,3)]+[trace(a,nu) for nu in (1,2,3)]

def check():
    assert moments([F(1)],[F(1)])[:3]==(1,1,F(5,4))
    # Exact quadratic shared-variable control with W=x^2 y^2, E=1/24.
    assert moments([F(0),F(0),F(1)],[F(0),F(0),F(1)])[0]==F(1,24)
    assert F(1,24)!=F(1,4)*F(1,4)
    # Upstream original all-identity staple check, same nontrivial degree.
    p=poly(F(8),64)
    oldprice,oldcolor=six_staples(64)
    u=moments(power(p,6),[F(1)])
    assert u[1]/u[0]==oldprice and (u[0]-u[3])/u[0]==oldcolor
    # Physically realizable fixed exterior: three identity, three imaginary-unit staples.
    assert actual_incident_traces(F(3,5),F(4,5))==[F(3,5)]*3+[F(4,5)]*3
    w=power(p,3)
    t=time.monotonic()
    r=moments(w,w)
    elapsed=time.monotonic()-t
    assert r[3]==r[4]
    assert r[1]**2<r[0]*r[2]
    assert 0<r[1]/r[0]<1
    eta=relative_error(8,64,6)
    digest=hashlib.sha256(("\n".join(map(str,r[:3]))+"\n").encode()).hexdigest()
    print(json.dumps(dict(scope="fixed-exterior conditional gauge, no Ward",side=6,beta=8,J=64,
                          polynomial_degrees=[len(w)-1]*2,moment_scan_pairs=((len(w)+1)//2+1)*((len(w)+1)//2),
                          q012_sha256=digest,normalized_q1=float(r[1]/r[0]),normalized_q2=float(r[2]/r[0]),
                          full_relative_weight_eta_below_2m50=eta<F(1,2**50),moment_seconds=round(elapsed,3),
                          regression="aligned upstream equality, mixed Haar control, symmetry, positivity"),indent=2))
    with open("shared-link-q012.json","w") as f:
        json.dump(dict(Q0=str(r[0]),Q1=str(r[1]),Q2=str(r[2]),
                       scalar_omitted="exp(-2*beta*6)",source="normalized plaquette price 1-Re U"),f,indent=2)

if __name__=="__main__":
    check()
