# Own test of OriginalShortPairedGramRelative851 and OriginalShortRectRelativeInverse851 (pure python).
import random, math, sys, time
R=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); t0=time.time()
def H(A): return [[A[i][j].conjugate() for i in range(len(A))] for j in range(len(A[0]))]
def mm(A,B):
    Bt=list(zip(*B)); return [[sum(x*y for x,y in zip(r,c)) for c in Bt] for r in A]
def chol(G):
    n=len(G); L=[[0j]*n for _ in range(n)]
    for j in range(n):
        d=G[j][j].real-sum(abs(L[j][k])**2 for k in range(j));
        if d<=0: raise ValueError
        L[j][j]=complex(math.sqrt(d))
        for i in range(j+1,n): L[i][j]=(G[i][j]-sum(L[i][k]*L[j][k].conjugate() for k in range(j)))/L[j][j]
    return L
def hlog(G): return sum(math.log(L.real) for L in (lambda C:[C[i][i] for i in range(len(C))])(chol(G))) # 1/2 log det
def lmin(G): # rigorous-ish: bisection on Cholesky success, returns lower value
    lo,hi=0.0,min(G[i][i].real for i in range(len(G)))*1.0000001
    for _ in range(45):
        m=(lo+hi)/2
        try: chol([[G[i][j]-(m if i==j else 0) for j in range(len(G))] for i in range(len(G))]); lo=m
        except ValueError: hi=m
    return lo
tot=lambda A,B: sum(abs(x-y) for r,s in zip(A,B) for x,y in zip(r,s))
col=lambda A: max(sum(abs(A[i][j]) for i in range(len(A))) for j in range(len(A[0])))
def ratios(A,B):
    G,K=mm(A,H(A)),mm(B,H(B)); k=min(lmin(G),lmin(K)); l=abs(hlog(K)-hlog(G))
    r1=l/(tot(G,K)/(2*k)); r2=l/(max(col(A),col(B))*tot(A,B)/k)   # c^2=1/k
    return l,k,r1,r2
g=lambda s=1: complex(R.gauss(0,s),R.gauss(0,s))
worst=[0,0]; cnt=0
for m,n,N in ((1,1,300),(1,3,300),(2,3,300),(3,3,200),(3,6,200),(5,8,60),(8,12,25)):
    w=[0,0]; kk=9e9
    for _ in range(N):
        A=[[g() for _ in range(n)] for _ in range(m)]; e=10**R.uniform(-4,.5); one=R.random()<.5
        if R.random()<.4 and m>1: # nearly dependent rows -> small floor
            t=10**R.uniform(-3,-1); A[1]=[x+t*y for x,y in zip(A[0],A[1])]
        B=[r[:] for r in A]
        if one: B[R.randrange(m)][R.randrange(n)]+=g(e)
        else: B=[[x+g(e) for x in r] for r in B]
        l,k,r1,r2=ratios(A,B); w=[max(w[0],r1),max(w[1],r2)]; kk=min(kk,k); cnt+=1
    worst=[max(a,b) for a,b in zip(w,worst)]
    print(f"  m={m} n={n} N={N} min floor {kk:.1e} max lhs/rhs Gram {w[0]:.4f} rect {w[1]:.4f}")
print("random pairs",cnt,"worst",worst)
# hill climb to attack the bound
for m,n in ((1,1),(1,2),(2,2),(2,3)):
    best=0
    for which in (0,1):
        A=[[g() for _ in range(n)] for _ in range(m)]; B=[[x+g(.3) for x in r] for r in A]; cur=ratios(A,B)[2+which]
        for it in range(1500):
            s=10**R.uniform(-3,-.3); A2=[[x+g(s) for x in r] for r in A]; B2=[[x+g(s) for x in r] for r in B]
            try: v=ratios(A2,B2)[2+which]
            except (ValueError,ZeroDivisionError): continue
            if v>cur: A,B,cur=A2,B2,v
        print(f"  hill climb m={m} n={n} {'rect' if which else 'Gram'}: max ratio {cur:.6f}")
# volume: banded row-local A = 1 + eps nearest neighbour, one local change
print("volume: single-entry change in banded frames")
for m in (4,8,16,32,64):
    R2=random.Random(5); A=[[0j]*m for _ in range(m)]
    for i in range(m): A[i][i]=1+0j; A[i][(i+1)%m]+=.2; A[i][(i-1)%m]+=.15j
    B=[r[:] for r in A]; B[1][2]+=.1; l,k,r1,r2=ratios(A,B)
    print(f"  m={m:3d} |half log ratio|={l:.6f} floor={k:.4f} rect bound={l/r2:.5f}")
# necessity: floor assumed at only one endpoint
for e in (1e-2,1e-6,1e-12):
    print(f"  floor from G=1 only, H={e:g}: lhs {abs(math.log(e))/2:.2f} vs (1/2)|H-G|={(1-e)/2:.2f}")
print("time",round(time.time()-t0,1))
