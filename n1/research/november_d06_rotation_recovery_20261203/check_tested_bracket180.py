"""Exact leading coefficient of the R180 three-link fixture."""
from itertools import combinations, product
from math import comb
N=6
z=(0,0,0); O=(0,0,0); A=(1,0,0); B=(0,1,0); C=(0,0,1)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sc(s,a): return tuple(s*x for x in a)
def sub(a,b): return add(a,sc(-1,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def br(a,b): return tuple(2*(a[(i+1)%3]*b[(i+2)%3]-b[(i+1)%3]*a[(i+2)%3]) for i in range(3))
def st(x,i,s=1): return tuple((v+(s if j==i else 0))%N for j,v in enumerate(x))
def sumn(a):
 out=z
 for it in a: out=add(out,it)
 return out
def eval(f,x,nu):
 def u(x,i):return f.get((x,i),z)
 def B(x,i,j):return sub(add(u(x,i),u(st(x,i),j)),add(u(x,j),u(st(x,j),i)))
 def E(x,i,j,k):
  l=[B(x,i,j),B(st(x,j),i,k),B(x,j,k)]
  r=[B(st(x,i),j,k),B(x,i,k),B(st(x,k),i,j)]
  return sc(2,sumn(sub(br(l[a],l[b]),br(r[a],r[b])) for a,b in combinations(range(3),2)))
 def W(x,p,q):
  d=sumn(sub(E(st(x,i,-1),i,p,q),E(x,i,p,q)) for i in range(3) if i not in (p,q))
  c=sumn(sc(4*s,br(B(st(x,i,-1),i,j),B(st(st(x,i,-1),j),i,other))) for j,other,s in [(p,q,1),(q,p,-1)] for i in range(3) if i!=j)
  return sub(d,c)
 def G(x,mu): return sumn(sub(B(x,mu,j),B(st(x,j,-1),mu,j)) for j in range(3) if j!=mu)
 co=[]
 for mu in range(3):
  if mu==nu:continue
  def tW(x): return add(W(x,nu,mu),W(st(x,nu,-1),nu,mu))
  L=sc(-2,sub(sc(2,tW(x)),add(tW(st(x,mu,-1)),tW(st(x,mu)))))
  co.append((mu,L,G(x,mu),dot(L,G(x,mu))))
 return co

def plaquette_spin_trace(slots):
    # Clifford basis e_0^a e_1^b, with e_i^2=1 and e_1 e_0=-e_0 e_1.
    out = [1, 0, 0, 0]
    for pos, axis, orient in zip(slots, (0, 1, 0, 1), (+1, +1, -1, -1)):
        new = out.copy()
        for mask, coeff in enumerate(out):
            reorder = -1 if axis == 0 and mask & 2 else 1
            new[mask ^ (1 << axis)] += coeff*reorder*orient*(-1)**pos
        out = new
    return 4*out[0]


def spin_roster():
    total = 0
    for n in range(2, 13):
        slots = list(combinations(range(2*n), 4))
        traces = [plaquette_spin_trace(s) for s in slots]
        assert set(traces) <= {-8, 8}
        assert traces.count(-8) == 2*comb(n, 4)+comb(n+2, 4)+comb(n+1, 4)
        assert 6*sum(traces) == 8*n*(n-1)*(2*n*n-4*n-3)
        assert sum(traces) != 0
        total += len(slots)
    print(f"{total} exact Wilson Clifford plaquette words; nonzero roster for each n=2,...,12")


if __name__ == "__main__":
    assert eval({(O,0):A,(O,1):B,(O,2):C}, st(O,0), 1) == [
        (0, (8,0,16), (0,0,0), 0),
        (2, (-16,-32,-8), (1,0,-1), -8),
    ]
    print("actual Wilson bracket/force stencil coefficient = -8 (nonzero)")
    spin_roster()
