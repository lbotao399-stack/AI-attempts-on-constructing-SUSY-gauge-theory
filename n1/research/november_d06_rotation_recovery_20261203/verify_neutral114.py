"""Exact original-clock bookkeeping on synthetic, finite positive transfer laws.
Not a numerical SU(2) calculation. Joint endpoint predictors, independent
explicit cyclic joint probability, nonuniform diagonal weights, degenerate
ties, both thermal arcs, and the failure of naive overlap replacement.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

V=range(3)
def mat(f): return tuple(tuple(f(i,j) for j in V) for i in V)
def mm(a,b): return mat(lambda i,j:sum(a[i][k]*b[k][j] for k in V))
def tr(a): return sum(a[i][i] for i in V)
def tp(a): return mat(lambda i,j:a[j][i])
def diag(v): return mat(lambda i,j:v[i] if i==j else F(0))
O=tuple(tuple(F(i,3) for i in row) for row in [(1,2,-2),(2,1,2),(2,-2,-1)])
assert mm(tp(O),O)==diag([1,1,1])
checked=[0]*6
for root in [(3,2,2),(4,2,2)]:
    lam=tuple(x*x for x in root)
    @lru_cache(None)
    def kp(n): # n half steps, rational square root transfer
        return mm(mm(O,diag([F(x)**n for x in root])),tp(O))
    for N in [40,44]:
      Z=sum(F(v)**N for v in lam)
      p=[F(v)**N/Z for v in lam]
      for B in [2,3,4]:
        L=2*B+1
        t=2*L+2
        assert 0<t-L and 0<N-t-L
        fs=[F(1),F(2),F(-3)]
        m=sum(kp(2*N)[i][i]*fs[i] for i in V)/Z
        f=diag([v-m for v in fs])
        Af=mm(mm(tp(O),f),O)
        assert sum(Af[i][i]*p[i] for i in V)==0
        mid=mm(mm(kp(2*B),f),kp(2*B))
        g=mat(lambda i,j:mid[i][j]/kp(4*B)[i][j])
        def word(g):
          return mm(mm(kp(1),mat(lambda i,j:g[i][j]*kp(4*B)[i][j])),kp(1))
        def undress(Q):
          a=mm(mm(tp(O),Q),O)
          return mat(lambda i,j:a[i][j]/F(root[i]*root[j])**L)
        assert undress(word(g))==Af # ALL arbitrary degeneracy entries incl ties
        checked[0]+=9
        # Nonsymmetric endpoint contamination: oriented reflected word matters.
        e=mat(lambda i,j:F(2*i-j+i*j+1,10**5))
        D=word(e); E=undress(D)
        full=tr(mm(mm(mm(kp(2*(N-t-L)),tp(D)),kp(2*(t-L))),D))/Z
        assert full==sum(p[i]*(F(lam[j],lam[i])**t)*E[j][i]**2 for i in V for j in V)
        assert full>0
        checked[1]+=1
        for rmin in [F(1),F(min(lam),max(lam)),F(1,2)]:
            pairs=[(i,j) for i in V for j in V if rmin<=F(lam[j],lam[i])<=1]
            # multiple actual nontrivial masks, not signed differences of energies
            for mask in [pairs,pairs[::2],pairs[1::2]]:
                norm=sum(p[i]*E[j][i]**2 for i,j in mask)
                assert rmin**t*norm<=full
                checked[2]+=1
                for s in [0,B,N//2]:
                  arc=sum(p[i]*E[j][i]**2*((F(lam[j],lam[i])**s)
                      +((F(lam[j],lam[i])**(N-s)) if lam[i]!=lam[j] else 0))
                          for i,j in mask)
                  assert 0<=arc<=2*norm
                  checked[3]+=1
        def raw(s):
          pts=[(-B)%N,B,(s-B)%N,(s+B)%N]
          times=sorted(set(pts)); total=F(0)
          for states in product(V, repeat=len(times)):
            by=dict(zip(times,states)); w=F(1)
            for k,t0 in enumerate(times):
              t1=times[(k+1)%len(times)]
              w*=kp(2*((t1-t0)%N))[by[t0]][by[t1]]
            total+=w*g[by[pts[0]]][by[pts[1]]]*g[by[pts[2]]][by[pts[3]]]
          return total/Z
        def target(s):
          return tr(mm(mm(mm(kp(2*(N-s)),f),kp(2*s)),f))/Z
        for sep in [2*B+1,2*B+2,N//2]:
          assert raw(sep)==target(sep); checked[4]+=1
        for sep in [0,1,B]:
          assert raw(sep)!=target(sep); checked[5]+=1
print('PASS: matched native-basis entries, noncommuting sewn norms, masked restores, arc inequalities, separated equalities, overlapping unequal controls:', *checked)
