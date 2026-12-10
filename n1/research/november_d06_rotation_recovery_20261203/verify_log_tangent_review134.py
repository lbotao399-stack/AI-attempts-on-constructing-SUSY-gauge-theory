#!/usr/bin/env python3
"""Independent finite checks for the R134 anchored skew-current proof.
These check exact path and thermal identities, not a continuum theorem.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import hashlib
from itertools import product

here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203/'
pins={
  'r116_research/hessian_candidate116.md':'08adb4dee4839c4e14df91edc954df05e4445e87',
  'r117_research/sandwich117.md':'e91501096e72978cbbaed5c09857360d7c7a5d45',
  'r117_research/sandwich_review117.md':'615a90896c0123fc50f5932cb826fd5c0d5b7884',
  'r117_research/flip117.md':'2f262908c32852321d5754cd941755124641bc73',
  'r127_research/ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
  'r133_research/diagonal_tangent133.md':'3107243a7e4332a9d8fe53f532a48e708c14ee72',
  'r133_research/diagonal_hopping133.md':'b8d87a59afe562f2e565b9e4d03da6e9cf56af73',
  'r130_research/reverse_gate130.md':'bb4e1890ae2722e526f450ccc87bf512fe5fa3f3',
}
def blob(p):
    b=p.read_bytes()
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for path,h in pins.items():
    name=Path(path).name
    paths=[here/name, here.parent/path, here.parent/'r133_leads/replay_repo'/scope/name]
    assert any(p.is_file() and blob(p)==h for p in paths),path

# Signed permutation matrices are exactly represented by their action on the
# three color coordinate vectors.  The three 90-degree rotations are actual
# SO(3) adjoints of unit SU(2) elements; the minus signs on wrapping bonds
# are the AP spin transition, not a color rotation.
Id=(1,2,3)
rots=((1,3,-2),(-3,2,1),(2,-1,3))
def mul(A,B): return tuple((1 if b>0 else -1)*A[abs(b)-1] for b in B)
def inv(A):
    out=[0]*3
    for j,a in enumerate(A): out[abs(a)-1]=(1 if a>0 else -1)*(j+1)
    return tuple(out)
def power(A,n):
    out=Id
    for _ in range(n):out=mul(out,A)
    return out

D=tuple(range(6))
def rev(d):return d^1
def hop(x,d,n):
    i=d//2; v=1 if d%2==0 else -1
    y=list(x);y[i]=(y[i]+v)%n;y=tuple(y)
    root=x if v==1 else y
    return y,(root,i),v

def edge_matrix(e,n):
    x,i=e
    # deterministic noncommuting color rotations on the original torus
    c=power(rots[(i+x[(i+1)%3])%3],1+(sum(x)+i)%3)
    return tuple(-a for a in c) if x[i]==n-1 else c

def walk(x,word,n):
    out=Id; records=[]
    for d in word:
        y,e,sign=hop(x,d,n); m=edge_matrix(e,n)
        if sign<0:m=inv(m)
        out=mul(out,m); records.append((x,y,e,sign))
        x=y
    return x,out,records

def words(l,prev=None):
    if l==0: yield ();return
    for d in D:
        if prev is not None and d==rev(prev):continue
        for w in words(l-1,d):yield (d,)+w

def backwards(w):return tuple(rev(d) for d in w[::-1])
def profile(x):return Q(x[0]+2*x[1]*x[2]+x[2]**2,7)

# Compare the two independent mark enumeration schemes.  Scheme A translates
# every rooted word/occurrence to fixed anchor (0,positive first direction).
# Scheme B chooses two outward NB legs from that stored edge, enforcing only
# the immediate-bounce restrictions at the cut.  Each record includes its
# original root and exact directed word; repeated traversal records are kept.
checks=Counter()
for n in (4,6):
  for l in range(1,6):
    a=Counter(); b=Counter()
    for w in words(l):
      _,_,records=walk((0,0,0),w,n)
      for j,(_,_,(root,i),_) in enumerate(records):
        if i!=0:continue
        x0=tuple((-v)%n for v in root)
        a[(x0,w,j)]+=1
    for d in (0,1):
      mark_tail=(0,0,0) if d==0 else (1,0,0)
      mark_head=(1,0,0) if d==0 else (0,0,0)
      for j in range(l):
        for prefout in words(j,rev(d)):
          # The outward prefix is the inverse of the original inward prefix.
          # Its first step cannot immediately undo the backwards marked hop.
          x0,_,_=walk(mark_tail,prefout,n)
          suffixes=words(l-j-1,d)
          for suf in suffixes:
            w=backwards(prefout)+(d,)+suf
            b[(x0,w,j)]+=1
    assert a==b,(n,l,len(a),len(b))
    checks['marked-enumerations']+=1
    for (x0,w,j),multiplicity in a.items():
      assert multiplicity==1
      x1,M,rec=walk(x0,w,n)
      tail,head,e,orient=rec[j]
      assert e==((0,0,0),0)
      _,prefixback,_=walk(tail,backwards(w[:j]),n)
      _,central,_=walk(tail,w[j:j+1],n)
      _,suffix,_=walk(head,w[j+1:],n)
      assert M==mul(mul(inv(prefixback),central),suffix)
      assert profile(x0)-profile(x1)==sum(s*(profile(e[0])-profile(hop(e[0],2*e[1],n)[0])) for _,_,e,s in rec)
      visits=Counter(e for _,_,e,_ in rec)
      assert max(visits.values()) <= 1+(l-1)//4
      # Maximum degree is a subadditive quantity after splitting a marked
      # traversal.  No false independent per-leg beta cutoff is used.
      v1=Counter(e for _,_,e,_ in rec[:j]);v2=Counter(e for _,_,e,_ in rec[j+1:]);
      assert max(visits.values())<=1+max(v1.values(),default=0)+max(v2.values(),default=0)
      checks['signed-AP-fold-and-degree']+=1

# Independent finite real sine/cosine price.  Arbitrary edge marks here are
# just exact rational strict spectral amplitudes on four periodic labels.
# The mode p=pi/2 is an actual harmonic pair; p=0, pi yield the ties of Fourier
# geometry only, not ties of physical transfer.  Verify full-grid Parseval
# and gradient-pair amplification directly, independent of actual f-sum bound.
for v in product((Q(-2),Q(0),Q(3,5)),repeat=4):
    cs=sum(x*y for x,y in zip(v,(1,0,-1,0)))
    sn=sum(x*y for x,y in zip(v,(0,1,0,-1)))
    dc=sum(v);ny=sum(x*y for x,y in zip(v,(1,-1,1,-1)))
    assert dc**2/4+ny**2/4+(cs**2+sn**2)/2==sum(x*x for x in v)
    gradc=tuple(x-y for x,y in zip((1,0,-1,0),(0,-1,0,1)))
    grads=tuple(x-y for x,y in zip((0,1,0,-1),(1,0,-1,0)))
    A=sum(x*y for x,y in zip(v,gradc));B=sum(x*y for x,y in zip(v,grads))
    assert (A*A+B*B)==2*(cs*cs+sn*sn)
    for N in (2,4,6,10):
      for q in (Q(1,20),Q(1,4),Q(1,2),Q(9,10),Q(99,100)):
        E=(1-q)*(1-q**(N-1))
        W=(1-q**N)*(1+q)/(1-q)
        sigma=(1-q*q)/(2*q)
        ratio=(1+q)**3/(4*q*q)*(1-q**N)/(1-q**(N-1))
        assert sigma*sigma*W==E*ratio
        assert ratio<=4/(q*q)
        assert sigma*sigma*W*(A*A+B*B)==ratio*E*2*(cs*cs+sn*sn)
        checks['thermal-and-gradient']+=1
    checks['full-Parseval']+=1

q=Q(18,125);R=(5*q)**4/(25*(1-5*q))
assert 13*R<1 and Q(7,50)<Q(71,500)<q
print('PASS',len(pins),'source pins;',dict(checks),'and revisit/fugacity inequalities')
