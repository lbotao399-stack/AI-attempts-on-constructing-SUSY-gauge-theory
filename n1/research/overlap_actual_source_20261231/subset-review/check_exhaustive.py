"""Independent positional-mask and target monomial source-correction tests.

All scalars are exact pairs of Python integers representing Gaussian integers.
This is finite algebra, not a physical source/equivariance or convergence test.
"""
from itertools import product
from collections import Counter, defaultdict
from functools import lru_cache

Z=(0,0); ONE=(1,0); MINUS=(-1,0); I=(0,1); MI=(0,-1)
def add(z,w): return (z[0]+w[0],z[1]+w[1])
def mul(z,w): return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def star(z): return z[0],-z[1]
def scale(n,z): return n*z[0],n*z[1]
def times(*xs):
    a=ONE
    for x in xs:a=mul(a,x)
    return a
def total(xs):
    a=Z
    for x in xs:a=add(a,x)
    return a

# Actual Target spin matrices S=C_t gamma_axis: row-image, coefficient.
SPIN=[
    ((2,MI),(3,I),(0,MI),(1,I)),
    ((2,ONE),(3,ONE),(0,ONE),(1,ONE)),
    ((3,I),(2,I),(1,I),(0,I)),
    ((3,ONE),(2,MINUS),(1,MINUS),(0,ONE)),
]
# Letter fields: tag 0 = bilinear, tag 1 = strength; field label is a tuple.
# Profile id and side stand for distinguishable strictly-half-supported tests.
# A Gaussian-integer amplitude tracks the coefficient carried by the actual
# scalar multiple of the reflected Schwartz profile.
def mk_bil(u,prof,amp=ONE):return ((0,u),prof,1,amp)
def mk_str(r,s,a,prof,amp=ONE):return ((1,r,s,a),prof,1,amp)
def grade(a): return a[0][0]
def odd(w): return sum(map(grade,w))
def rletter(axis,a):
    fld,prof,side,amp=a
    if fld[0]==0:
        r=(0,1-fld[1]); phase=ONE
    else:
        _,rho,sigma,alpha=fld
        beta,phase=SPIN[axis][alpha]
        phase=scale((-1)**((rho==axis)+(sigma==axis)),phase)
        r=(1,rho,sigma,beta)
    return r,prof,-side,mul(phase,star(amp))
def refl(axis,w):return tuple(rletter(axis,a) for a in reversed(w))

# Split enumeration independently in two forms.
@lru_cache(None)
def splits(word, nosign=False):
    if not word:return (((),(),1),)
    a,*tail=word
    ts=splits(tuple(tail),nosign)
    return tuple(((a,)+p,q,s) for p,q,s in ts)+tuple(
        (p,(a,)+q,s if nosign else s*(-1)**(grade(a)*odd(p))) for p,q,s in ts)
def direct(word):
    records=[]
    for mask in product((0,1),repeat=len(word)):
        p=tuple(a for i,a in enumerate(word) if mask[i])
        q=tuple(a for i,a in enumerate(word) if not mask[i])
        sign=(-1)**sum(grade(word[i])*grade(word[j])
            for i in range(len(word)) for j in range(i+1,len(word))
            if not mask[i] and mask[j])
        records.append((p,q,sign))
    return records
def join(p,q):
    return (p[0]+q[0],p[1]+q[1],p[2]*q[2]*(-1)**(odd(p[1])*odd(q[0])))

# Algebraically generic, deliberately non-real values; amplitude multilinearity
# mimics dependence on the test profile. Word order changes coefficient.
def seed(w):
    if not w:return ONE
    re=1+sum((i+1)*(sum(a[0])+a[1]+3*a[2]) for i,a in enumerate(w))%5
    im=1+sum((i+2)*(2*sum(a[0])+a[1]+a[2]) for i,a in enumerate(w))%3
    return times((re,im),*(a[3] for a in w))

@lru_cache(None)
def omega(w): return seed(w)
@lru_cache(None)
def positiveE(w):
    if odd(w)%2:return Z
    return seed(w)
@lru_cache(None)
def scalarE(axis,w):
    # Even scalar factorization: no mixed-half coefficient in log factor.
    # The mixed exp(D) coefficient is factored after moving all negative letters
    # to the left with their exact exterior sign.
    p=tuple(a for a in w if a[2]<0)
    q=tuple(a for a in w if a[2]>0)
    sign=(-1)**sum(grade(w[i])*grade(w[j])
        for i in range(len(w)) for j in range(i+1,len(w))
        if w[i][2]>0 and w[j][2]<0)
    return scale(sign,mul(star(positiveE(refl(axis,p))),positiveE(q)))

def correction(w,E,mode='good'):
    out=defaultdict(lambda:Z)
    rec=splits(w,mode=='nosign')
    if mode=='dedup':rec=tuple(dict.fromkeys(rec))
    for p,q,sgn in rec:out[q]=add(out[q],scale(sgn,E(p)))
    return {w:z for w,z in out.items() if z!=Z}

def evaluate(w,E):return total(scale(sgn,mul(E(p),omega(q))) for p,q,sgn in splits(w))
def gram(axis,u,v,E,mode='good'):
    c=correction(u,E,mode)
    d=correction(v,E,mode)
    terms=[]
    for x,a in c.items():
        for y,b in d.items():
            rx=refl(axis,x)
            if mode=='noreverse':rx=tuple(rletter(axis,k) for k in x)
            aa=a if mode=='noconj' else star(a)
            terms.append(times(aa,omega(rx+y),b))
    return total(terms)

# Exhaust every binary parity list to length 8 (positions may have identical
# values), including all fixed consecutive boundary splits.
even=(0,); odd_l=(1,)
# Reuse target letter encoding as simple graded values.
A=mk_bil(0,0); B=mk_str(0,1,0,1)
mask_checks=0; join_checks=0
for n in range(9):
    for w in product((A,B),repeat=n):
        ss=splits(w); ds=direct(w)
        assert Counter(ss)==Counter(ds)
        assert len(ss)==2**n
        assert all(odd(p)+odd(q)==odd(w) for p,q,_ in ss)
        mask_checks+=len(ds)
        for cut in range(n+1):
            assert Counter(ss)==Counter(join(p,q) for p in splits(w[:cut]) for q in splits(w[cut:]))
            join_checks+=len(ds)
print("exact parity-mask equivalence",mask_checks,"block joins",join_checks)

# Every axis and all finite pairs of words with total length <= 5,
# over two distinct even and two distinct odd letter profiles, repeats allowed.
letters=(mk_bil(0,0,I),mk_bil(1,1),mk_str(0,1,0,0),mk_str(2,3,1,1,MI))
mutations={}
pairs=0; reversal_checks=0
for axis in range(4):
    E=lambda w:scalarE(axis,w)
    lists=[tuple(product(letters,repeat=n)) for n in range(6)]
    for x in letters:
        assert rletter(axis,rletter(axis,x))==x
    for n in range(6):
        for w in lists[n]:
            rw=refl(axis,w)
            assert refl(axis,rw)==w
            assert Counter(splits(rw))==Counter((refl(axis,p),refl(axis,q),sgn*(-1)**(odd(p)*odd(q))) for p,q,sgn in splits(w))
            assert E(rw)==star(E(w))
            reversal_checks+=len(splits(w))
    for n in range(6):
        for k in range(n+1):
            for u in lists[k]:
                for v in lists[n-k]:
                    w=refl(axis,u)+v
                    a=evaluate(w,E)
                    b=gram(axis,u,v,E)
                    assert a==b,(axis,u,v,a,b)
                    for mode in ('nosign','dedup','noreverse','noconj'):
                        if mode not in mutations and gram(axis,u,v,E,mode)!=a:
                            mutations[mode]=(axis,u,v,a,gram(axis,u,v,E,mode))
                    pairs+=1
assert set(mutations)=={'nosign','dedup','noreverse','noconj'}
# Intentionally destroy each actual scalar assumption, using the same receiver.
axis=3; E=lambda w:scalarE(axis,w)
u=(letters[0],);v=(letters[1],)
wu=refl(axis,u)+v
def bad_factor(w):return add(E(w),ONE) if w in (wu,refl(axis,wu)) else E(w)
assert bad_factor(refl(axis,wu))==star(bad_factor(wu))
assert bad_factor(wu)!=mul(bad_factor(refl(axis,u)),bad_factor(v))
assert evaluate(wu,bad_factor)!=gram(axis,u,v,bad_factor)
mutations['cross-half factorization']=(wu,)
def bad_reflect(w):
    p=tuple(a for a in w if a[2]<0);q=tuple(a for a in w if a[2]>0)
    ep=star(positiveE(refl(axis,p)))
    if p==refl(axis,u):ep=add(ep,I)
    sign=(-1)**sum(grade(w[i])*grade(w[j])
        for i in range(len(w)) for j in range(i+1,len(w)) if w[i][2]>0 and w[j][2]<0)
    return scale(sign,mul(ep,positiveE(q)))
assert bad_reflect(refl(axis,u))!=star(bad_reflect(u))
assert bad_reflect(wu)==mul(bad_reflect(refl(axis,u)),bad_reflect(v))
assert evaluate(wu,bad_reflect)!=gram(axis,u,v,bad_reflect)
mutations['reflection conjugacy']=(wu,)
# Odd removed scalar coefficients can upset both cross cancellation and parity;
# use one odd letter in each opposite half, with nonzero odd E and correctly
# factored mixed scalar coefficient. This deliberately breaches only evenE
# on the relevant singleton subsets; reflection is chosen by conjugation.
u=(letters[2],);v=(letters[3],)
def bad_even(w):
    p=tuple(a for a in w if a[2]<0);q=tuple(a for a in w if a[2]>0)
    return mul(star(seed(refl(axis,p))),seed(q))
assert bad_even(refl(axis,u))==star(bad_even(u)) and bad_even(refl(axis,v))==star(bad_even(v))
assert bad_even(refl(axis,u)+v)==mul(bad_even(refl(axis,u)),bad_even(v))
assert evaluate(refl(axis,u)+v,bad_even)!=gram(axis,u,v,bad_even)
mutations['odd scalar']=(u,v)
# mapDomain may merge distinct words: compare explicit double sum before/after
# a deliberately many-to-one map to synthetic equal canonical product profiles.
def j(w):return len(w)%2
def push(f):
    h=defaultdict(lambda:Z)
    for x,c in f.items():h[j(x)]=add(h[j(x)],c)
    return h
def K(x,y):return (2*x+y+1,x-2*y)
f=correction((letters[0],letters[0],letters[1]),E)
g=correction((letters[1],letters[1]),E)
raw=total(times(star(c),K(j(x),j(y)),d) for x,c in f.items() for y,d in g.items())
pushval=total(times(star(c),K(x,y),d) for x,c in push(f).items() for y,d in push(g).items())
assert raw==pushval
wrong={j(x):c for x,c in f.items()}
assert total(times(star(c),K(x,y),d) for x,c in wrong.items() for y,d in push(g).items())!=raw
mutations['overwrite mapDomain collision']=(f,)
print("exact actual-axis reflected pairs",pairs,"reversal split checks",reversal_checks)
print("killed mutations:",', '.join(mutations))
print("PASS: exhaustive finite positional/source-sign checks; no physical claim")
