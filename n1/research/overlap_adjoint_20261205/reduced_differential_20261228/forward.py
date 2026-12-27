"""Forward-only comparison at N=14. Run with the project CPU runner.

The coordinates are divided powers with the color index on the *primal*
binary quadratics. Only the middle term is projected. No Hermitian product,
reverse arrow, invariant nullspace, or modular lifting is used.
"""
from collections import Counter, defaultdict
from itertools import accumulate
from random import Random

P = 65537
assert __debug__ and all(P % n for n in range(2, 257))
N = 14
# An entry (a,b,i) stands for derivatives (a,b), color x^(2-i)y^i.
O = [(d-b,b,i) for d in range(1,N+1) for b in range(d+1) for i in range(3)]
B = [(d-b,b,i) for d in range(N-1) for b in range(d+1) for i in range(3)]
oid = {v:1<<k for k,v in enumerate(O)}
bid = {v:k for k,v in enumerate(B)}
def deg(v):
    a,b,i = v
    return a+b
def wt(v):
    a,b,i = v
    return 2-2*i,a-b
cost = list(accumulate((deg(v) for v in O),initial=0))

def odds(left,r,start=0,word=0,c=0,s=0):
    if not r:
        if not left:
            yield word,c,s
        return
    for k in range(start,len(O)-r+1):
        if cost[k+r]-cost[k] > left:
            break
        v = O[k]
        u,t = wt(v)
        yield from odds(left-deg(v),r-1,k+1,word | (1<<k),c+u,s+t)

def evens(left,h,start=0,word=(),c=0,s=0):
    if not h:
        yield left,word,c,s
        return
    for k in range(start,len(B)):
        v = B[k]
        if h*(2+deg(v)) > left:
            break
        u,t = wt(v)
        yield from evens(left-2-deg(v),h-1,k,word+(k,),c+u,s+t)

def enumerate_space(n,r,h):
    table = Counter()
    zero = []
    for budget,bs,c,s in evens(n-cost[r],h):
        for mask,u,t in odds(budget+cost[r],r):
            table[c+u,s+t] += 1
            if c+u==0 and s+t==0 and h<=1:
                zero.append((mask,bs[0] if bs else -1))
    four = tuple(table[a,b] for a,b in [(0,0),(2,0),(0,2),(2,2)])
    dim = four[0]-four[1]-four[2]+four[3]
    assert dim >= 0
    if h<=1:
        assert len(zero)==len(set(zero))==four[0]
    print('N,r,h',n,r,h,'m00,m20,m02,m22',four,'trivial',dim)
    return zero,dim

def bits(mask):
    while mask:
        x = mask & -mask
        yield x
        mask ^= x

def sign(n):
    return 1-2*(n&1)

# In the new convention delta(X0,X1,X2) = (2 X0 X1, X0 X2, 2 X1 X2).
# Linearize each ordered term as X_i Y_j - X_j Y_i for an even input.
def split(v,even):
    a,b,k = v
    i,j,h = ((0,1,2),(0,2,1),(1,2,2))[k]
    for l in range(a+1):
        for m in range(b+1):
            if l+m==0:
                continue
            if even:
                yield oid[l,m,i],bid[a-l,b-m,j],h
                yield oid[l,m,j],bid[a-l,b-m,i],-h
            elif l+m<a+b:
                yield oid[l,m,i],oid[a-l,b-m,j],h
ds = {oid[v]:list(split(v,False)) for v in O}
db = {bid[v]:list(split(v,True)) for v in B}

def delta(z):
    mask,b = z
    for old in bits(mask):
        rest = mask ^ old
        pos = (rest & (old-1)).bit_count()
        for x,y,t in ds[old]:
            if rest & (x|y):
                continue
            n = pos + (x>y) + (rest & (x-1)).bit_count() + (rest & (y-1)).bit_count()
            yield (rest | x | y,b),sign(n)*t
    if b!=-1:
        for x,y,t in db[b]:
            if not mask & x:
                yield (mask | x,y),sign((mask & (x-1)).bit_count())*t

def rotate(group,raising):
    def next_letter(v,idx):
        a,b,i = v
        if group==0:
            k = i if raising else 2-i
            return (idx[a,b,i+(-1 if raising else 1)],k) if k else None
        if raising:
            return (idx[a+1,b-1,i],a+1) if b else None
        return (idx[a-1,b+1,i],b+1) if a else None
    odd = {oid[v]:next_letter(v,oid) for v in O}
    even = {bid[v]:next_letter(v,bid) for v in B}
    def apply(z):
        mask,b = z
        for src in bits(mask):
            if odd[src] is not None:
                dest,t = odd[src]
                if not mask & dest:
                    rest = mask ^ src
                    n = (rest & (src-1)).bit_count() + (rest & (dest-1)).bit_count()
                    yield (rest | dest,b),sign(n)*t
        if b!=-1 and even[b] is not None:
            dest,t = even[b]
            yield (mask,dest),t
    return apply
rot = [(rotate(g,True),rotate(g,False)) for g in (0,1)]

def images(op,v):
    w = defaultdict(int)
    for z,t in v:
        for y,s in op(z):
            w[y] += t*s
    return {y:s for y,s in w.items() if s}

def verify():
    count = 0
    for one in (O,B):
        for v in one:
            z = (oid[v],-1) if one is O else (0,bid[v])
            assert not images(delta,delta(z))
            for g,(E,F) in enumerate(rot):
                for A in (E,F):
                    assert images(A,delta(z)) == images(delta,A(z))
                a = Counter(images(E,F(z)))
                a.subtract(images(F,E(z)))
                assert a == Counter({z:wt(v)[g]})
            count += 1
    print('integral generator checks',count)

# Rows of FE and the forward arrows, on joint weight zero.
def matrices(target,incoming):
    row_id = {v:i for i,v in enumerate(target)}
    rotators = []
    for E,F in rot:
        rows = [[] for _ in target]
        for k,z in enumerate(target):
            for u,t in images(F,E(z)).items():
                rows[row_id[u]].append((k,t))
        rotators.append(rows)
    arrows = []
    for domain in (incoming,target):
        columns = [[] for _ in domain]
        output_id = row_id.copy() if domain is incoming else {}
        for k,z in enumerate(domain):
            for u,t in delta(z):
                if domain is incoming:
                    assert u in output_id
                columns[k].append((output_id.setdefault(u,len(output_id)),t))
        arrows.append((columns,len(output_id)))
    return rotators,arrows

def matvec(arrow,v):
    columns,n = arrow
    assert len(columns) == len(v)
    out = [0]*n
    for j,x in enumerate(v):
        if x:
            for k,t in columns[j]:
                out[k] += x*t
    return [x%P for x in out]

# On weight zero FE acts by J(J+1); the product annihilates all J>0.
# Leave the integer scalar on the trivial representation in place.
def project(rotators,v,h):
    for rows,bound in zip(rotators,(8+h,(N-2*h)//2)):
        for j in range(1,bound+1):
            a = j*(j+1)
            result = []
            for value,row in zip(v,rows):
                x = a*value
                for k,t in row:
                    x -= t*v[k]
                result.append(x%P)
            v = result
    return v

def add_column(piv,v):
    data = {j:x for j,x in enumerate(v) if x}
    while data:
        i = min(data)
        a = data[i]
        if i not in piv:
            t = pow(a,-1,P)
            piv[i] = {j:x*t%P for j,x in data.items()}
            return
        for j,x in piv[i].items():
            t = (data.get(j,0)-a*x)%P
            if t:
                data[j] = t
            else:
                data.pop(j,None)

def audit(h):
    target,dim = enumerate_space(N,8,h)
    if not dim:
        return
    incoming,_ = enumerate_space(N,7,h)
    R,(A,C) = matrices(target,incoming)
    trial = Random(20261228+h)
    pi,po = {},{}
    for k in range(dim+2):
        # Chosen integral test columns only certify lower bounds.
        v = [trial.randrange(P) for _ in incoming]
        u = [trial.randrange(P) for _ in target]
        a = project(R,matvec(A,v),h)
        b = project(R,u,h)
        if k==0:
            for w in (a,b):
                for pair in rot:
                    for op in pair:
                        assert not any(t%P for t in images(op,zip(target,w)).values())
        assert not any(matvec(C,a))
        add_column(pi,a)
        add_column(po,matvec(C,b))
    print('projected forward ranks, trials',len(pi),len(po),k+1)
    print('incoming pivot rows',sorted(pi))
    print('outgoing pivot rows',sorted(po))
    assert len(pi)+len(po)==dim

if __name__=='__main__':
    verify()
    for h in range(4):
        audit(h)
    assert enumerate_space(18,12,0)[1]==0
    print('PASS')
