"""Outward interval replay of PR81 (4), full chi; fixed-N tree coefficient only."""
from itertools import combinations, combinations_with_replacement
from math import factorial
from fractions import Fraction as F
from mpmath import iv
import sympy as sp
import argparse

IDS = list(combinations(range(4),2))
def contractions():
    pauli = (sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.diag(1,-1))
    gamma = [sp.diag(1,1,-1,-1)]
    gamma += [sp.BlockMatrix([[sp.zeros(2),sp.I*p],[-sp.I*p,sp.zeros(2)]]).as_explicit() for p in pauli]
    chi=[gamma[a]*gamma[b] for a,b in IDS]
    T=[gamma[b] if a==0 else sp.zeros(4) for a,b in IDS]
    S=[v*gamma[0] for v in chi]
    result = []
    for matrices in (chi,T,S):
        for projection in (sp.eye(4),gamma[0]):
            terms=[]
            for a,left in enumerate(matrices):
                for k,u in enumerate([sp.eye(4)]+gamma):
                    M=-projection*left*u
                    for b,right in enumerate(chi):
                        trace=sp.trace(M*right)
                        assert trace.is_Integer
                        if trace: terms.append((a,b,k,int(trace)))
            result.append(terms)
    return result

def as_iv(q):
    return iv.mpf(q.numerator)/q.denominator

def rational_pi():
    # Machin identity, with both alternating tails enclosed explicitly.
    def atan_bounds(q):
        A=sum((-1)**k * q**(2*k+1)/(2*k+1) for k in range(30))
        return A,A+q**61/61
    a,A=atan_bounds(F(1,5)); b,B=atan_bounds(F(1,239))
    lo,hi=as_iv(16*a-4*B),as_iv(16*A-4*b)
    return iv.mpf([lo.a,hi.b])

def taylor_sin_cos(x):
    # Use polynomials of degree 63 and 62 (both are valid degree-63
    # Taylor approximants) plus the Lagrange remainder, 0 <= x < 4.
    assert x.a>=0 and x.b<4
    eps=iv.mpf(4)**64/factorial(64)
    err=iv.mpf([-eps.b,eps.b])
    x2=x*x
    def series(parity):
        poly=iv.mpf(0)
        for k in reversed(range(32)):
            poly=poly*x2+iv.mpf((-1)**k)/factorial(2*k+parity)
        return poly
    return x*series(1)+err,series(0)+err

def evaluate(N,m,traces):
    t=N//3
    # Midpoint real spatial link symbols; boson pole symbols are constructed
    # algebraically below. No floating inputs or infinite momentum truncation.
    pi=rational_pi()
    halves=[taylor_sin_cos(pi*j/N) for j in range(N//2+1)]
    ws=[2*t[0] for t in halves]
    hs=[t[1] for t in halves]
    ss=[taylor_sin_cos(2*pi*j/N)[0] for j in range(N//2+1)]
    vals=[[iv.mpf(0) for _ in range(6)] for _ in range(3)]
    total=0

    def poles(cosh_minus_one):
        v=cosh_minus_one
        sh=iv.sqrt(v*(v+2))
        assert sh.a>0
        return sh,1/(1+v+sh)

    for jp in combinations_with_replacement(range(N//2+1),3):
        sizes=[jp.count(j) for j in set(jp)]
        mult=6
        for c in sizes:
            mult//=factorial(c)
        mult *= 2**sum(0<j<N//2 for j in jp)
        total += mult
        if jp==(0,0,0): continue
        ws3=[ws[j] for j in jp]; hs3=[hs[j] for j in jp]; ss3=[ss[j] for j in jp]
        d=[v*v/2 for v in ws3]; w=sum(d)
        sb,rb=poles(w)
        W=[iv.mpc(0,iv.sqrt(2*w))]+ws3
        C=[iv.sqrt(1+w/2)]+hs3
        # Analytically continued real-axis clover polynomial, no conjugate.
        rows=[]
        for i,j in IDS:
            v=[iv.mpf(0) for _ in range(4)]
            v[j]=C[i]*C[j]*W[i];v[i]=-C[i]*C[j]*W[j]
            rows.append(v)
        gram=[[sum(v[i]*u[i] for i in range(4)) for u in rows] for v in rows]
        b=1+m+w
        sf,rf=poles(((m+w)**2+sum(v*v for v in ss3))/(2*b))
        norm_b=3/(2*sb*(1-rb**N))
        norm_f=1+rf**N
        scalar=(w*w+sum(v*v for v in d)+2*m*(1+w)+m*m)/(4*b*b*sf)
        for dti,tm in enumerate((t-1,t,t+1)):
            bn,bf=rb**tm,rb**(N-tm)
            fn,ff=rf**tm,rf**(N-tm)
            X=[[iv.mpc(g.real*(bn+bf)*norm_b,g.imag*(bn-bf)*norm_b)
                for g in row] for row in gram]
            Y=[scalar*(fn-ff)/norm_f,(fn+ff)/(2*b*norm_f)]
            Y += [iv.mpc(0,v*(fn-ff)/(2*b*sf*norm_f)) for v in ss3]
            for i,terms in enumerate(traces):
                if (dti==1)!=(i<2): continue
                vals[dti][i] += mult*sum(coef*(X[a][bb]*Y[k]).real for a,bb,k,coef in terms)
    assert total==N**3
    for dti,tm in enumerate((t-1,t,t+1)):
        p=1+m
        fn,ff=p**(N-tm-1),p**(tm-1)
        Y=[(fn-ff)/(2*(p**N+1)),(fn+ff)/(2*(p**N+1))]
        for i,terms in enumerate(traces):
            if (dti==1)!=(i<2): continue
            vals[dti][i] += sum(coef*Y[k]*(-2 if a<3 else 1)/N
                                for a,b,k,coef in terms if a==b and k<2)
    c1,c2=[N*v for v in vals[1][:2]]
    tau1,tau2,s1,s2=[N*N*(b-a)/2 for a,b in zip(vals[0][2:],vals[2][2:])]
    D=c1*tau2-c2*tau1 # N^9 delta / g^4, limiting g->0
    H=s2*tau1-s1*tau2 # N^10 H_bare / g^4, limiting g->0
    return D,H,max(abs(v).b for v in (c1,c2,tau1,tau2,s1,s2))

def interval(a,b):
    # a,b are integral numerators in units of the original mass cap.
    return iv.mpf([a,b])/2592

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--dps',type=int,default=32)
    p.add_argument('--slices',type=int,default=1)
    p.add_argument('--periods',nargs='+',type=int,default=[12,18,24])
    p.add_argument('--bracket',action='store_true',help='require opposite endpoint signs, not full-box H positivity')
    args=p.parse_args(); iv.dps=args.dps
    norms=contractions()
    floors={12:(16157,15670),18:(10625,1801),24:(9099,131),42:(7737,0)}
    caps={12:354,18:247,24:219,42:203}
    archived={12:"0.9890964843463613",18:"0.20212909828519096",24:"0.07063155971213467"}
    err=iv.mpf(1)/10**12
    for N in args.periods:
        assert N%6==0 and N>=12
        boxes_count=args.slices
        for j in range(boxes_count):
            # Entire original mass cap, rational outward subinterval.
            m=iv.mpf([-boxes_count+2*j,-boxes_count+2*j+2])/(2592*boxes_count)
            D,H,C=evaluate(N,m,norms)
            print(f"N={N} box {j+1}/{boxes_count}: D={D} H={H} Cmax={C}",flush=True)
            df,hf=floors.get(N,(0,0))
            assert D.a>df and (args.bracket or H.a>hf)
            if N in caps: assert C<caps[N]
        for endpoint in (-1,0,1):
            D,H,_=evaluate(N,interval(endpoint,endpoint),norms)
            Fscaled=N**3*H/D
            print(f"N={N} m={endpoint}/2592: D={D} H={H} NF={H/D} N^4F={Fscaled}",flush=True)
            assert D.a>0 and (H.b<0 if args.bracket and endpoint<0 else H.a>0)
            if args.bracket and N==42:
                if endpoint==-1: assert H.b< -41
                if endpoint==0: assert H.a>91
            if endpoint==0 and N in archived:
                assert abs(H/D-iv.mpf(archived[N])).b<err

if __name__=='__main__':
    main()
