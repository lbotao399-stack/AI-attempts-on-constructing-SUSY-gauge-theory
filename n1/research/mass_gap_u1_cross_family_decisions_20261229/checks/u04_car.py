# Own CAR checks at singular rank / zero overlap. Pure python, no input files.
import random, math, cmath, sys, time
from fractions import Fraction as Fr
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
R=random.Random(seed)
def cr(v,i,n):   # creator on state list
    o=[0j]*len(v); b=1<<i
    for s,x in enumerate(v):
        if x!=0 and not s&b:
            o[s|b]+= -x if bin(s&(b-1)).count('1')&1 else x
    return o
def an(v,i,n):
    o=[0j]*len(v); b=1<<i
    for s,x in enumerate(v):
        if x!=0 and s&b:
            o[s^b]+= -x if bin(s&(b-1)).count('1')&1 else x
    return o
def add(a,b,c=1): return [x+c*y for x,y in zip(a,b)]
def ip(a,b): return sum(x.conjugate()*y for x,y in zip(a,b))
def nrm(a): return math.sqrt(abs(ip(a,a)))
def J(n): # real skew, J^2=-1, blocks (2k,2k+1)
    M=[[0]*n for _ in range(n)]
    for k in range(0,n,2): M[k][k+1]=1; M[k+1][k]=-1
    return M
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def partner(u): # -J conj(u)
    n=len(u); j=J(n); return [-sum(j[a][b]*u[b].conjugate() for b in range(n)) for a in range(n)]
def pairs(vecs,m): # quaternionic Gram-Schmidt: m orthonormal pairs from vecs
    out=[]
    for u in vecs:
        u=u[:]
        for _ in range(2):
            for w in out:
                c=sum(a.conjugate()*b for a,b in zip(w,u)); u=[x-c*y for x,y in zip(u,w)]
        l=math.sqrt(sum(abs(x)**2 for x in u))
        if l<1e-8: continue
        u=[x/l for x in u]; out+= [u,partner(u)]
        if len(out)==2*m: break
    assert len(out)==2*m
    return out
def rv(n,sup=None): return [complex(R.gauss(0,1),R.gauss(0,1)) if sup is None or i in sup else 0j for i in range(n)]
def proj(vs,n): return [[sum(v[i]*v[j].conjugate() for v in vs) for j in range(n)] for i in range(n)]
def Kpairs(T):
    n=len(T); S=mm(T,J(n))
    sk=max(abs(S[i][j]+S[j][i]) for i in range(n) for j in range(n)); assert sk<1e-12,sk
    return [(i,j,S[i][j]*math.pi/2) for i in range(n) for j in range(i+1,n) if S[i][j]!=0]
TAB={}
def pt(n,i,j): # a+_i a+_j as sparse list (s->t,sign)
    k=(n,i,j)
    if k not in TAB:
        l=[]
        for s in range(1<<n):
            if not s>>i&1 and not s>>j&1:
                g=bin(s&((1<<j)-1)).count('1'); t=s|1<<j; g+=bin(t&((1<<i)-1)).count('1')
                l.append((s,t|1<<i,-1 if g&1 else 1))
        TAB[k]=l
    return TAB[k]
def Kap(kp,v,n):
    o=[0j]*len(v)
    for i,j,c in kp:
        cc=c.conjugate() if isinstance(c,complex) else c
        for s,t,g in pt(n,i,j):
            if v[s]!=0: o[t]+=g*c*v[s]
            if v[t]!=0: o[s]-=g*cc*v[t]
    return o
def expK(T,v,sg=1):
    n=len(T); kp=[(i,j,sg*c/4) for i,j,c in Kpairs(T)]
    for _ in range(4):
        term=v; out=v
        for k in range(1,60):
            term=[x/k for x in Kap(kp,term,n)]; out=add(out,term)
            if nrm(term)<1e-17: break
        v=out
    return v
def half(P): n=len(P); return [[P[i][j]-(0.5 if i==j else 0) for j in range(n)] for i in range(n)]
def vac(n): v=[0j]*(1<<n); v[0]=1+0j; return v
def Q10(P1,P0,v): return expK(half(P1),expK(half(P0),v,-1))
def ph(v,j): return [x*(1j)**((j*bin(s).count('1'))%4) for s,x in enumerate(v)]
def P4Q(P1,P0,v):
    o=[0j]*len(v)
    for j in range(4): o=add(o,ph(Q10(P1,P0,ph(v,-j%4)),j),.25)
    return o
t0=time.time()
print("A. rotation (1),(2), n=8 modes")
n=8
def ran(m,sup=None): return pairs([rv(n,sup) for _ in range(m+3)],m) if m else []
cases=[("0->4",ran(0),ran(2)),("4->8",ran(2),ran(4)),("0->8",ran(0),ran(4)),("2->6",ran(1),ran(3)),
 ("4->4 generic",ran(2),ran(2)),("4->4 P1P0=0",ran(2,range(4)),ran(2,range(4,8))),
 ("4->4 P1P0 rank2",pairs([rv(n,range(0,2)),rv(n,range(2,4))],2),pairs([rv(n,range(0,2)),rv(n,range(4,8))],2)),
 ("2->4",ran(1),ran(2)),("0->2",ran(0),ran(1))]
for nm,a,b in cases:
    P0,P1=proj(a,n),proj(b,n); s0,s1=expK(P0,vac(n)),expK(P1,vac(n))
    occ=0
    for v in b: # filled: a+(v) s1 =0
        o=[0j]*len(s1)
        for i in range(n): o=add(o,cr(s1,i,n),v[i])
        occ=max(occ,nrm(o))
    q=Q10(P1,P0,s0); p=P4Q(P1,P0,s0)
    print(f"  {nm:16s} |<Psi0,Psi1>|={abs(ip(s0,s1)):.2e} filled err {occ:.1e} ||QPsi0-Psi1||={nrm(add(q,s1,-1)):.1e} ||P4QPsi0-Psi1||={nrm(add(p,s1,-1)):.1e} ||P4QPsi0||={nrm(p):.1e}")
print("  time",round(time.time()-t0,1)); t0=time.time()
def Xop(v,j,n): # X=P+ J a+ + P- a ; plus = first half
    if j<n//2: # (J a+)_j
        return cr(v,j+1,n) if j%2==0 else [-x for x in cr(v,j-1,n)]
    return an(v,j,n)
def word(w,v,n):
    for j in reversed(w): v=Xop(v,j,n)
    return v
def Om(n): v=[0j]*(1<<n); v[(1<<(n//2))-1]=1+0j; return v
def Cinv(n):
    j=J(n); return [[j[a][b]*(1 if b<n//2 else -1) for b in range(n)] for a in range(n)]
def Dm(Pi): n=len(Pi); return [[Pi[i][j] if i<n//2 else ((i==j)-Pi[i][j]) for j in range(n)] for i in range(n)]
print("B. deletion identity <Om+,(DX)_i W Psi> = sum_j [(1-D)C^-1]_ij <Om+,(d_j W)Psi>, no division")
pis=[("rk4 generic",ran(2)),("rk4, P+Pi singular",pairs([rv(n,range(0,2)),rv(n,range(4,6))],2)),("rk4 = P-",ran(2,range(4,8))),
     ("rk4 one line mixed one in P-",pairs([rv(n,range(6,8)),rv(n,range(0,6))],2)),("rk8 (index 4)",ran(4)),("rk0 (index -4)",[])]
for nm,vs in pis:
    Pi=proj(vs,n); D=Dm(Pi); Psi=expK(Pi,vac(n)); O=Om(n); Ci=Cinv(n)
    E=[[(i==j)-D[i][j] for j in range(n)] for i in range(n)]; M=mm(E,Ci)
    err=big=0; cnt=0
    for k in (1,3,5,7):
        for _ in range(60):
            # bias to charge-allowed words
            W=[R.randrange(n) for _ in range(k)]
            f=word(W,Psi,n); x=[ip(O,Xop(f,j,n)) for j in range(n)]
            L=[sum(D[i][j]*x[j] for j in range(n)) for i in range(n)]
            dl=[ip(O,word(W[:r]+W[r+1:],Psi,n)) for r in range(k)]
            Rr=[sum((-1)**r*M[i][W[r]]*dl[r] for r in range(k)) for i in range(n)]
            err=max(err,max(abs(a-b) for a,b in zip(L,Rr))); big=max(big,max(map(abs,L))); cnt+=1
    # det of D via elimination
    A=[r[:] for r in D]; det=1
    for c in range(n):
        p=max(range(c,n),key=lambda r:abs(A[r][c]))
        if abs(A[p][c])<1e-13: det=0; break
        if p!=c: A[p],A[c]=A[c],A[p]; det=-det
        det*=A[c][c]
        for r in range(c+1,n):
            q=A[r][c]/A[c][c]; A[r]=[a-q*b for a,b in zip(A[r],A[c])]
    print(f"  {nm:30s} <Om+,Psi>={abs(ip(O,Psi)):.2e} |det D|={abs(det):.2e} words {cnt} max|side|={big:.3f} max err={err:.1e}")
print("  time",round(time.time()-t0,1)); t0=time.time()
print("C. variation Psi' = -1/2 lam^T C D' lam Psi (lam=a+J a+), central difference")
for nm,vs in pis[:4]:
    Pi=proj(vs,n)
    # G anti-Hermitian quaternionic: G=X+ -J conj(X) J^-1..., build by averaging
    Z=[[complex(R.gauss(0,.3),R.gauss(0,.3)) for _ in range(n)] for _ in range(n)]
    Z=[[Z[i][j]-Z[j][i].conjugate() for j in range(n)] for i in range(n)]
    j_=J(n); Zb=[[z.conjugate() for z in r] for r in Z]; T=mm(mm(j_,Zb),j_); G=[[Z[a][b]-T[a][b] for b in range(n)] for a in range(n)]
    dPi=[[x-y for x,y in zip(r,s)] for r,s in zip(mm(G,Pi),mm(Pi,G))]
    def flow(t):
        U=[[complex(i==j) for j in range(n)] for i in range(n)]; term=[r[:] for r in U]
        for k in range(1,14):
            term=[[t*x/k for x in r] for r in mm(term,G)]; U=[[a+b for a,b in zip(r,s)] for r,s in zip(U,term)]
        Uh=[[U[b][a].conjugate() for b in range(n)] for a in range(n)]
        return mm(mm(U,Pi),Uh)
    h=1e-4
    def clean(P): # symmetrise rounding
        return [[(P[a][b]+P[b][a].conjugate())/2 for b in range(n)] for a in range(n)]
    sp,sm=expK(clean(flow(h)),vac(n)),expK(clean(flow(-h)),vac(n)); fd=[(a-b)/(2*h) for a,b in zip(sp,sm)]
    A=[[-x for x in r] for r in mm(j_,dPi)]; Psi=expK(Pi,vac(n))
    def lam(v,j): return add(an(v,j,n),cr(v,j+1,n) if j%2==0 else [-x for x in cr(v,j-1,n)])
    o=[0j]*len(Psi)
    for b in range(n):
        lb=lam(Psi,b)
        for a in range(n):
            if A[a][b]!=0: o=add(o,lam(lb,a),-.5*A[a][b])
    print(f"  {nm:30s} vacuum coeff {abs(ip(Om(n),Psi)):.1e} ||Psi'||={nrm(fd):.3f} ||difference||={nrm(add(fd,o,-1)):.1e}")
print("  time",round(time.time()-t0,1)); t0=time.time()
print("D. charge n+ - n- of nonzero words; needed index=0 mod 4 for charge -2 term to vanish")
for nm,vs in pis+[("rk6 (index 2)",ran(3))]:
    Psi=expK(proj(vs,n),vac(n)); O=Om(n); mx={}
    for k in (0,2,4,6):
        for _ in range(250):
            W=[R.randrange(n) for _ in range(k)]; q=sum(1 if j<n//2 else -1 for j in W)
            mx[q]=max(mx.get(q,0),abs(ip(O,word(W,Psi,n))))
    print(f"  {nm:30s} nonzero charges",sorted(q for q in mx if mx[q]>1e-12)," max at charge -2: %.1e"%mx.get(-2,0))
print("  time",round(time.time()-t0,1)); t0=time.time()
print("E. one-mode raw word reduction, exact, all words length<=12")
c=((0,0),(1,0)); a=((0,1),(0,0)); I=((1,0),(0,1)); Z0=((0,0),(0,0))
def m2(x,y): return tuple(tuple(sum(x[i][k]*y[k][j] for k in range(2)) for j in range(2)) for i in range(2))
cls={I:(0,1),c:(1,1),a:(1,1),m2(c,a):(2,Fr(3,2)),m2(a,c):(2,Fr(3,2)),Z0:(0,0)}
half_ok=all(Fr((m2(c,a)[i][j]-m2(a,c)[i][j]),2)+Fr(int(i==j),2)==m2(c,a)[i][j] for i in range(2) for j in range(2))
lvl={I:1}; tot=1; ok=True; worst=0
from collections import Counter
cur=Counter({I:1})
for q in range(0,13):
    ok&=set(cur)<=set(cls)
    for M in cur:
        for v in (Fr(0),Fr(1,1000),Fr(1,10),Fr(1),Fr(10)):
            deg,_=cls[M]
            price= 0 if M==Z0 else (v**2+Fr(1,2) if deg==2 else v**deg)
            worst=max(worst,Fr(price)/(2*(1+v))**q); ok&= not(deg==2 and q<2)
    nx=Counter()
    for M,k in cur.items(): nx[m2(c,M)]+=k; nx[m2(a,M)]+=k
    cur=nx
print("  contact 1/2 identity",half_ok,"closed under six classes",ok,"max price/(2(1+v))^q =",worst)
print("F. grouping by mode with swap sign; antisymmetrised Pfaffian kernel at arbitrary rank")
nn=4; bad=0; N=3000
def let(v,l): return cr(v,l[1],nn) if l[0] else an(v,l[1],nn)
for _ in range(N):
    W=[(R.randrange(2),R.randrange(nn)) for _ in range(R.randrange(1,11))]
    inv=sum(1 for i in range(len(W)) for j in range(i) if W[j][1]>W[i][1]); S=sorted(W,key=lambda l:l[1])
    st=[complex(R.randrange(-3,4)) for _ in range(16)]
    x=y=st
    for l in reversed(W): x=let(x,l)
    for l in reversed(S): y=let(y,l)
    if any(abs(p-(-1)**inv*q)>0 for p,q in zip(x,y)): bad+=1
print("  grouped-word mismatches",bad,"of",N)
def pf(M):
    m=len(M)
    if m==0: return 1
    return sum((-1)**(j-1)*M[0][j]*pf([[M[p][q] for q in range(1,m) if q!=j] for p in range(1,m) if p!=j]) for j in range(1,m))
def asym(v,i,n): # A=(ca-ac)/2
    return add(cr(an(v,i,n),i,n),an(cr(v,i,n),i,n),-1)
mx=mxv=0
for nm,vs in pis+[("rk2",ran(1)),("rk4 coordinate",pairs([rv(n,range(0,2)),rv(n,range(6,8))],2))]:
    P=proj(vs,n); Psi=expK(P,vac(n))
    for _ in range(25):
        ms=R.sample(range(n),4); k=R.randrange(0,4); syms=ms[:k]; rest=ms[k:]
        lets=[];
        for i in syms: lets+=[(1,i),(0,i)]
        lets+=[(R.randrange(2),i) for i in rest]
        if len(lets)%2: lets=lets[:-1]
        st=Psi
        L=lets[2*k:]
        for l in reversed(L): st=cr(st,l[1],n) if l[0] else an(st,l[1],n)
        for i in reversed(syms): st=[x/2 for x in asym(st,i,n)]
        val=ip(Psi,st)
        def Kk(u,v): # <u v> ; filled one-particle vectors w: <c_i a_j>=conj P_ij
            if u[0]==v[0]: return 0
            if u[0]: return P[u[1]][v[1]].conjugate()
            return (u[1]==v[1])-P[v[1]][u[1]].conjugate()
        M=[[0 if p==q else (Kk(lets[p],lets[q])-Kk(lets[q],lets[p]))/2 for q in range(len(lets))] for p in range(len(lets))]
        mx=max(mx,abs(val-pf(M))); mxv=max(mxv,abs(val))
print(f"  symbol words vs Pf[(K-K^T)/2]: max err {mx:.1e} max value {mxv:.3f}")
print("  time",round(time.time()-t0,1))
