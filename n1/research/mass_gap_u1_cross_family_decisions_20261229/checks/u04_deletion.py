# Deletion identity at singular rank with TARGETED words (nonzero sides), general plus-dimension np.
import random, math, sys, time
R=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); t0=time.time()
def cr(v,i):
    b=1<<i; return {s|b:(-x if bin(s&(b-1)).count('1')&1 else x) for s,x in v.items() if not s&b}
def an(v,i):
    b=1<<i; return {s^b:(-x if bin(s&(b-1)).count('1')&1 else x) for s,x in v.items() if s&b}
def Jm(n):
    M=[[0]*n for _ in range(n)]
    for k in range(0,n,2): M[k][k+1]=1; M[k+1][k]=-1
    return M
def partner(u): # -J conj u
    o=[0j]*len(u)
    for k in range(0,len(u),2): o[k]=-u[k+1].conjugate(); o[k+1]=u[k].conjugate()
    return o
def qgs(vecs):
    out=[]
    for u in vecs:
        for _ in range(2):
            for w in out:
                c=sum(a.conjugate()*b for a,b in zip(w,u)); u=[x-c*y for x,y in zip(u,w)]
        l=math.sqrt(sum(abs(x)**2 for x in u)); u=[x/l for x in u]; out+=[u,partner(u)]
    return out
def slater(vs,n):
    st={0:1+0j}
    for v in reversed(vs):
        o={}
        for i in range(n):
            if v[i]!=0:
                for s,x in cr(st,i).items(): o[s]=o.get(s,0)+v[i]*x
        st=o
    return st
def run(nm,n,np_,vs,trials,deg):
    P=[[sum(v[i]*v[j].conjugate() for v in vs) for j in range(n)] for i in range(n)]
    D=[[P[i][j] if i<np_ else (i==j)-P[i][j] for j in range(n)] for i in range(n)]
    J=Jm(n); Ci=[[J[a][b]*(1 if b<np_ else -1) for b in range(n)] for a in range(n)]
    M=[[sum(((i==k)-D[i][k])*Ci[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    Psi=slater(vs,n); om=(1<<np_)-1
    def X(v,j):
        if j<np_: return cr(v,j+1) if j%2==0 else {s:-x for s,x in cr(v,j-1).items()}
        return an(v,j)
    def val(w):
        v=Psi
        for j in reversed(w): v=X(v,j)
        return v
    need=np_-len(vs) # n+ - n-
    err=big=term=0; nz=0; skipped=0
    for _ in range(trials):
        k=R.choice(deg)
        # total word X_i W has k+1 letters, charge 'need'
        npl=(k+1+need)//2; nmi=k+1-npl
        if npl<0 or nmi<0 or (k+1+need)%2 or npl>np_ or nmi>n-np_: skipped+=1; continue
        W=R.sample(range(np_),npl)+R.sample(range(np_,n),nmi); R.shuffle(W); W=W[1:]
        if R.random()<.3 and len(W)>1: W[R.randrange(len(W))]=W[R.randrange(len(W))]
        f=val(W); x=[X(f,j).get(om,0) for j in range(n)]
        L=[sum(D[i][j]*x[j] for j in range(n)) for i in range(n)]
        dl=[val(W[:r]+W[r+1:]).get(om,0) for r in range(k)]
        T=[[(-1)**r*M[i][W[r]]*dl[r] for r in range(k)] for i in range(n)]
        err=max(err,max(abs(a-sum(b)) for a,b in zip(L,T))); m=max(map(abs,L)); big=max(big,m); nz+=m>1e-10
        term=max([term]+[abs(t) for r in T for t in r])
    print(f"  {nm:34s} n={n} dimP+={np_} rk={len(vs)} <Om+,Psi>={abs(Psi.get(om,0)):.1e} words {trials-skipped} nonzero {nz} max|side|={big:.3f} max|term|={term:.3f} err={err:.1e}")
def rv(n,sup=None): return [complex(R.gauss(0,1),R.gauss(0,1)) if sup is None or i in sup else 0j for i in range(n)]
e=lambda i,n:[1+0j if k==i else 0j for k in range(n)]
run("generic",8,4,qgs([rv(8),rv(8)]),300,(1,3,5,7))
run("one line in P- exactly",8,4,qgs([rv(8,range(4,8)),rv(8)]),300,(3,5,7))
run("range = P-",8,4,qgs([e(4,8),e(6,8)]),300,(7,))
run("coordinate lines (0,1),(4,5)",8,4,qgs([e(0,8),e(4,8)]),300,(3,5,7))
run("index 2, rk6",8,4,qgs([rv(8) for _ in range(3)]),300,(1,3,5))
run("index -2, rk2",8,4,qgs([rv(8)]),300,(1,3,5))
run("index 4, rk8, nontrivial D",12,4,qgs([rv(12) for _ in range(4)]),60,(3,5,7))
run("index -4, rk4, nontrivial D",12,8,qgs([rv(12) for _ in range(2)]),60,(3,5,7))
print("time",round(time.time()-t0,1))
