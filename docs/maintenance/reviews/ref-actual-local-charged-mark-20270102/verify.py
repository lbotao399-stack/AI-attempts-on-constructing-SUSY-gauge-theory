from itertools import product, combinations

# lambda and xi share one ordered exterior algebra: lambda modes < n,
# xi modes >= n. xi normalized contractions are nonzero in pairs
# (2j,2j+1), values arbitrary signed exact integers.
def add(*ps):
    out={}
    for p in ps:
        for k,v in p.items(): out[k]=out.get(k,0)+v
    return {k:v for k,v in out.items() if v}
def mul(A,B):
    out={}
    for a,x in A.items():
      for b,y in B.items():
        if set(a)&set(b): continue
        s=(-1)**sum(i>j for i in a for j in b)
        c=tuple(sorted(a+b))
        out[c]=out.get(c,0)+s*x*y
    return {k:v for k,v in out.items() if v}
def word(A):
    p={():1}
    for a in A: p=mul(p,a)
    return p
def g(i): return {(i,):1}
n=8
pairs={(2*j,2*j+1):(-1)**j*(j+1) for j in range(n//2)}
def avg(p):
    out={}
    for k,v in p.items():
       l=tuple(i for i in k if i<n)
       xi=tuple(i-n for i in k if i>=n)
       if len(xi)%2: continue
       for a,b in zip(xi[::2],xi[1::2]):
          v*=pairs.get((a,b),0)
       out[l]=out.get(l,0)+v
    return {k:v for k,v in out.items() if v}
def sigma(i): return add(g(i),g(i+n))
choices=lambda j:[word([sigma(2*j),sigma(2*j+1)]),sigma(2*j),sigma(2*j+1)]
checks=0
for ids in product(range(4),repeat=4):
    # retain literal distinct sites only; include all site permutations.
    if len(set(ids))<4: continue
    for modes in product(range(3),repeat=4):
        pieces=[choices(j)[mode] for j,mode in zip(ids,modes)]
        assert avg(word(pieces)) == word([avg(p) for p in pieces])
        checks+=1
# Same-site two odd fields: averaging lambda product has extra contraction.
a,b=sigma(0),sigma(1)
assert avg(mul(a,b))!=mul(avg(a),avg(b))
print(f"PASS {checks} distinct-site ordered exterior products, and a same-site counterexample")
