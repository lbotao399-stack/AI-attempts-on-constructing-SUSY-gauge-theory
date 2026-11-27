"""Exact N4 physical separated full-chi mark at rational unit circle points."""
import hashlib,json,math,time
from functools import lru_cache
from itertools import product
import numpy as np
import sympy as S
from wilson_gauge import geometry, initial, PLANES
from ward_sample import GAMMA, measure
R=S.Rational
Z=S.I
idq=tuple(map(R,(1,0,0,0)))
N=4; m=R(1); geo=geometry(N); xyz,pos,neg=geo
gam=[S.Matrix(g.tolist()).applyfunc(S.nsimplify) for g in GAMMA]
g2=[gam[a]*gam[b] for a,b in PLANES]
I4=S.eye(4);I3=S.eye(3); I12=S.eye(12)

def kernel():
    # F is the scalar pre-inverse for the free Dirac operator. Spatial
    # size=64; time antiperiodicity gives (T0+T0^-1)^2=2.
    sp=list(product(range(N),repeat=3)); ind={x:i for i,x in enumerate(sp)}
    Ts=[]
    for mu in range(3):
        t=S.zeros(64)
        for j,q in enumerate(sp):
            Q=list(q);Q[mu]=(Q[mu]+1)%N;t[j,ind[tuple(Q)]]=1
        Ts.append(t)
    A=(4+m)*S.eye(64)-sum(((t+t.T)/2 for t in Ts),S.zeros(64))
    Bs=[(t-t.T)/2 for t in Ts]
    W=A*A+S.eye(64)-sum((b*b for b in Bs),S.zeros(64))
    P=(W*W-2*A*A).inv(method="DM")
    a=(W*P)[:,0];b=(A*P)[:,0]
    # T e_0 is -e_3, T^-1 e_0=e_1.
    f=[a,b,S.zeros(64,1),-b]
    def Ft(t):
        tt=t%4;return f[tt]*((-1)**(t//4) if t//4>=0 else (-1 if (t//4)%2 else 1))
    D=[]
    for t in range(4):
        sa=A*f[t]-(Ft(t+1)+Ft(t-1))/2
        bt=(Ft(t+1)-Ft(t-1))/2
        bS=[bs*f[t] for bs in Bs]
        for j in range(64):
            D.append(S.kronecker_product(sa[j]*I4-gam[0]*bt[j]-sum((bS[k][j]*gam[1+k] for k in range(3)),S.zeros(4)),I3))
    @lru_cache(None)
    def at(x,y):
        dz=[int(i-j) for i,j in zip(xyz[x],xyz[y])]
        j=np.ravel_multi_index(tuple(i%4 for i in dz),(4,)*4)
        return D[int(j)]*(-1 if dz[0]<0 else 1)
    # Exact scalar K inversion and full Dirac impulse residual on all 256 sites.
    for x in range(256):
        v=(4+m)*at(x,0)
        for mu in range(4):
            a,b=int(pos[x,mu]),int(neg[x,mu])
            sf=-1 if mu==0 and xyz[x,0]==3 else 1
            sb=-1 if mu==0 and xyz[x,0]==0 else 1
            v-=sf*S.kronecker_product((I4-gam[mu])/2,I3)*at(a,0)
            v-=sb*S.kronecker_product((I4+gam[mu])/2,I3)*at(b,0)
        assert (v-(I12 if x==0 else S.zeros(12))).applyfunc(S.expand)==S.zeros(12),x
    return at

def aq(q):
    w,x,y,z=q;v=S.Matrix([x,y,z])
    X=S.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
    return (2*w*w-1)*I3+2*v*v.T+2*w*X

def exfield(u,x):
    def mul(a,b):
        va=S.Matrix(a[1:]);vb=S.Matrix(b[1:])
        return (a[0]*b[0]-va.dot(vb),*list(a[0]*vb+b[0]*va+va.cross(vb)))
    def walk(x,path):
        q=idq
        for d,sgn in path:
            if sgn<0: x=int(neg[x,d])
            r=u.get((x,d),idq)
            if sgn<0:r=(r[0],*[-v for v in r[1:]])
            q=mul(q,r)
            if sgn>0:x=int(pos[x,d])
        return S.Matrix(q[1:])
    out=[]
    for a,b in PLANES:
        p=((a,1),(b,1),(a,-1),(b,-1))
        out.append(sum((walk(x,p[i:]+p[:i]) for i in range(4)),S.zeros(3,1))/2)
    return out

def measure_exact(free,u):
    # Δ=U V: each directed endpoint block at most rank 4 on SU(2).
    pieces=[]
    for (x,mu),q in u.items():
        if q==idq:continue
        y=int(pos[x,mu]);dr=aq(q)-I3
        C,H=dr.rank_decomposition()
        a,b=((I4-gam[mu])/2).rank_decomposition()
        aa,bb=((I4+gam[mu])/2).rank_decomposition()
        seam=(-1 if mu==0 and xyz[x,0]==3 else 1)
        pieces+= [(x,y,-seam*S.kronecker_product(a,C), S.kronecker_product(b,H)),
                   (y,x,-seam*S.kronecker_product(aa,H.T), S.kronecker_product(bb,C.T))]
    def hstack(ms):return S.Matrix.hstack(*ms)
    def vstack(ms):return S.Matrix.vstack(*ms)
    k=sum(U.shape[1] for _,_,U,V in pieces)
    G=vstack([hstack([V*free(y,x2)*U2 for x2,y2,U2,V2 in pieces]) for x,y,U,V in pieces]).applyfunc(S.expand)
    K=S.eye(k)+G
    # K exact small inverse; inputs are Gaussian rational throughout.
    Ki=K.inv(method="DM")
    det=S.simplify(K.det(method="domain-ge"))
    assert det.is_Rational and det>0
    P=S.sqrt(det)
    assert P.is_Rational and P*P==det
    rhs=vstack([V*free(y,0) for x,y,U,V in pieces]).applyfunc(S.expand)
    T=(Ki*rhs).applyfunc(S.expand)
    assert (K*T-rhs).applyfunc(S.expand)==S.zeros(k,12)
    source=exfield(u,0)
    st=[sum((source[j][c]*g2[j] for j in range(6)),S.zeros(4)) for c in range(3)]
    chi=S.S.Zero;active=0
    for x in range(64,128): # N=4 original t=1 separated chi.
        ff=exfield(u,x)
        if all(f==S.zeros(3,1) for f in ff):continue
        active+=1
        prop=(free(x,0)-hstack([free(x,a)*U for a,b,U,V in pieces])*T).applyfunc(S.expand)
        rr=[sum((ff[j][c]*g2[j] for j in range(6)),S.zeros(4)) for c in range(3)]
        for c,d in product(range(3),repeat=2):
            block=prop.extract([3*i+c for i in range(4)],[3*i+d for i in range(4)])
            chi-=S.trace(rr[c]*block*st[d])
    chi=S.expand(chi)
    assert chi.is_Rational and chi!=0
    return P,chi,k,active

def main():
    tic=time.monotonic(); free=kernel();print("FREE exact residual 256/256",flush=True)
    dest=int(pos[0,0])
    fixed={(0,1): (R(12,13),R(5,13),0,0),(0,2):(R(15,17),0,R(8,17),0),
         (dest,1):(R(3,5),0,0,R(4,5)),(int(pos[dest,0]),2):(R(4,5),R(3,5),0,0)}
    hz=initial(4,np.random.default_rng(0),False)
    f0=measure(hz,geo,1.0)
    out=[]
    for t in (R(0),R(1,2),R(2,3)):
        den=1+t*t;q=((1-t*t)/den,2*t/den,0,0)
        u=dict(fixed);u[0,0]=q
        P,chi,k,active=measure_exact(free,u)
        w=hz.copy()
        for (x,mu),v in u.items():w[x,mu]=list(map(float,v))
        ft=measure(w,geo,1.0)
        chi0=ft["channels"][2][0][0]
        assert abs(float(chi)-chi0)<2e-14
        assert abs(math.log(float(P))-(ft["log_abs_pf"]-f0["log_abs_pf"]))<2e-10
        out.append(dict(t=str(t),P_over_free_P=str(P),chi=str(chi),weighted=str(P*chi),rank_dimension=k,active_sink_sites=active))
        print("verified",t,"k",k,"chi_err",abs(float(chi)-chi0),flush=True)
    p0=R(out[0]["P_over_free_P"])
    for r in out:r["weighted_over_reference_P"]=str(R(r["weighted"])/p0)
    with open("ward-n4-chi-exact-receipt.json","w") as outp:json.dump(dict(N=4,t=1,m=1,free_exact_sites=256,rows=out),outp,indent=2)
    print("exact points",len(out),"seconds",round(time.monotonic()-tic,2))

if __name__=="__main__":main()
