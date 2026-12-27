"""Finite checks for overlap_schedule_generation_dec26.md.

They test algebra only: colors, on-shell letters, short-distance coefficients of free fields,
the inequalities in the proof of Lemma 5, the exponents, and models of Lemmas 1 and 2.
No estimate of the packets is tested. Li Botao, operator. Claude Opus 5.6 (Anthropic).
Run: python3 -I -B check_overlap_schedule_generation_dec26.py
"""
import itertools
import random
import time
from fractions import Fraction as Fr

import numpy as np

P=2147483629
inv=lambda a:pow(a%P,P-2,P)
# on-shell letters: class 0:X+ (s^{k+1}t^k) 1:X- (s^k t^{k+1}) 2:F+ (s^{k+2}t^k) 3:F- (s^k t^{k+2}); key (class,k,a,c): s1^a.. t1^c..
NS=[1,0,2,0]; NT=[0,1,0,2]; W2=[3,3,4,4]   # twice the weight
def letters(cl,k): return [(cl,k,a,c) for a in range(k+NS[cl]+1) for c in range(k+NT[cl]+1)]
odd=lambda l:l[0]<2
lw=lambda l:W2[l[0]]+2*l[1]
fact=[1]
for i in range(1,30): fact.append(fact[-1]*i%P)
# s.xi.t = s1t1 x22 - s1t2 x21 - s2t1 x12 + s2t2 x11 ; x=(x11,x12,x21,x22)
def powers(x,n):  # (s.xi.t)^n/n! as dict (a,c)->coef , a = power of s1, c = power of t1
    c11,c12,c21,c22=x[3],-x[2],-x[1],x[0]
    out={}
    for i in range(n+1):
        for j in range(n+1-i):
            for k in range(n+1-i-j):
                l=n-i-j-k
                co=pow(c11,i,P)*pow(c12,j,P)*pow(c21,k,P)*pow(c22,l,P)%P*inv(fact[i]*fact[j]*fact[k]*fact[l])%P
                out[(i+j,i+k)]=(out.get((i+j,i+k),0)+co)%P
    return out
def taylor(l,x,n):  # letter l at xi, part raised by n derivatives -> dict letter->coef
    cl,k,a,c=l
    return {(cl,k+n,a+i,c+j):v for (i,j),v in powers(x,n).items() if v}
# contraction <l(xi) l'(0)>: derivatives of x_{a a'}.../det^p ; polynomials in x with det powers
def pmul_d(poly,var,p):  # derivative of poly/det^p wrt x[var] -> (poly', p+1): (dpoly*det - p*poly*ddet)
    out={}
    def add(e,v):
        out[e]=(out.get(e,0)+v)%P
    dd={0:(3,1),3:(0,1),1:(2,-1),2:(1,-1)}[var]
    for e,v in poly.items():
        if e[var]:
            f=list(e); f[var]-=1
            g=f[:]; g[0]+=1; g[3]+=1; add(tuple(g),v*e[var])
            g=f[:]; g[1]+=1; g[2]+=1; add(tuple(g),-v*e[var])
        g=list(e); g[dd[0]]+=1; add(tuple(g),-p*v*dd[1])
    return {e:v for e,v in out.items() if v}
cache={}
ix={(0,0):0,(0,1):1,(1,0):2,(1,1):3}
dvar={(0,0):(3,1),(0,1):(2,-1),(1,0):(1,-1),(1,1):(0,1)}  # d_{g g'} = s_g t_g' dual
def prop(l,m):
    "l at xi, m at 0; returns (poly,p) or None"
    if (l[0],m[0]) not in ((0,1),(1,0),(2,3),(3,2)): return None
    key=(l,m)
    if key in cache: return cache[key]
    # spin indices of the two base letters and derivative indices, all symmetric: distribute
    def split(q):
        cl,k,a,c=q
        s=[0]*a+[1]*(k+NS[cl]-a); t=[0]*c+[1]*(k+NT[cl]-c)
        return s[:NS[cl]],t[:NT[cl]],list(zip(s[NS[cl]:],t[NT[cl]:]))
    s1,t1,d1=split(l); s2,t2,d2=split(m)
    U=s1+s2; D=t1+t2
    if len(U)==1:
        e=[0]*4; e[ix[(U[0],D[0])]]+=1; poly={tuple(e):1}; p=2
    else:
        poly={}; p=3
        for pr in ((0,1),(1,0)):
            e=[0]*4; e[ix[(U[0],D[pr[0]])]]+=1; e[ix[(U[1],D[pr[1]])]]+=1; poly[tuple(e)]=poly.get(tuple(e),0)+1
    sg=1
    for (g,h) in d1:
        v,c=dvar[(g,h)]; poly=pmul_d(poly,v,p); p+=1; sg*=c
    for (g,h) in d2:
        v,c=dvar[(g,h)]; poly=pmul_d(poly,v,p); p+=1; sg*=-c
    r=({e:v*sg%P for e,v in poly.items()},p)
    cache[key]=r
    return r
def ev(pr,x):
    if pr is None: return 0
    poly,p=pr; det=(x[0]*x[3]-x[1]*x[2])%P; r=0
    for e,v in poly.items(): r+=v*pow(x[0],e[0],P)*pow(x[1],e[1],P)%P*pow(x[2],e[2],P)*pow(x[3],e[3],P)
    return r%P*pow(inv(det),p,P)%P
# fields: list of (coef, color, letters tuple) color 'd' delta, 'e' eps, ('p',i) pairings of 4
def types(w2):  # all (class,level) multisets of weight w2/2 with >=2 letters
    base=[(cl,k) for k in range(8) for cl in range(4) if W2[cl]+2*k<=w2]
    out=[]
    def rec(i,rem,cur):
        if rem==0 and len(cur)>=2: out.append(tuple(cur)); return
        for j in range(i,len(base)):
            v=W2[base[j][0]]+2*base[j][1]
            if v<=rem: rec(j,rem-v,cur+[base[j]])
    rec(0,w2,[]); return out
def sgn_sort(seq,oddf):
    seq=list(seq); s=1
    for i in range(1,len(seq)):
        j=i
        while j and seq[j-1]>seq[j]:
            if oddf(seq[j]) and oddf(seq[j-1]): s=-s
            seq[j-1],seq[j]=seq[j],seq[j-1]; j-=1
    return s,seq
PAIR=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
def add_out(vec,color,ls,co):
    "project on color components: m=2 (1,1); m=3 (1,2,3); m=4 (1,1,2,2)"
    m=len(ls)
    if m==2:
        ass=[((0,0),1)]
    elif m==3:
        ass=[(p,s) for p,s in (((0,1,2),1),((1,2,0),1),((2,0,1),1),((0,2,1),-1),((2,1,0),-1),((1,0,2),-1))]
    else:
        pr=PAIR[color[1]]
        ass=[]
        for v in ((0,1),(1,0)):
            c=[0]*4
            for q in range(2):
                for i in pr[q]: c[i]=v[q]
            ass.append((tuple(c),1))
    for c,s in ass:
        t,seq=sgn_sort([(c[i],ls[i]) for i in range(m)],lambda y:odd(y[1]))
        if any(seq[i]==seq[i+1] and odd(seq[i][1]) for i in range(m-1)): continue
        k=tuple(seq); vec[k]=(vec.get(k,0)+s*t*co)%P
def ope(u1,u2,x,w2):
    "weight w2/2 part of u1(xi)u2(0), with at least one contraction; u=(color,letters)"
    vec={}
    (c1,l1),(c2,l2)=u1,u2
    n1,n2=len(l1),len(l2)
    for r in range(1,min(n1,n2)+1):
        if n1+n2-2*r<2: continue
        for I in itertools.combinations(range(n1),r):
            for J in itertools.permutations(range(n2),r):
                co=1
                for i,j in zip(I,J):
                    co=co*ev(prop(l1[i],l2[j]),x)%P
                    if not co: break
                if not co: continue
                # fermion sign: move pairs together
                order=list(range(n1+n2)); al=list(l1)+list(l2)
                tgt=[]
                for i,j in zip(I,J): tgt+=[i,n1+j]
                rest=[i for i in order if i not in tgt]
                perm=tgt+rest; s=1
                for a in range(len(perm)):
                    for b in range(a+1,len(perm)):
                        if perm[a]>perm[b] and odd(al[perm[a]]) and odd(al[perm[b]]): s=-s
                R1=[i for i in range(n1) if i not in I]; R2=[j for j in range(n2) if j not in J]
                # color of the rest
                cols=[]
                if n1==2 and n2==2: cols=[('d',1,None)]
                elif {n1,n2}=={2,3}:
                    if r==2: continue
                    # eps with slot replaced
                    if n1==3: full=[None]*3; full=[('a',i) if i!=I[0] else ('b',R2[0]) for i in range(3)]
                    else: full=[('b',j) if j!=J[0] else ('a',R1[0]) for j in range(3)]
                    lst=[('a',i) for i in R1]+[('b',j) for j in R2]
                    pm=[lst.index(f) for f in full]
                    sg=1
                    for a in range(3):
                        for b in range(a+1,3):
                            if pm[a]>pm[b]: sg=-sg
                    cols=[('e',sg,None)]
                else: # eps eps
                    if r==1:
                        s1=1 if I[0]!=1 else -1; s2=1 if J[0]!=1 else -1   # eps_{i, rest}
                        cols=[('p',s1*s2,1),('p',-s1*s2,2)]
                    elif r==2:
                        # eps_{I0 I1 R}, eps_{J0 J1 R'} -> 2 delta
                        def es(p):
                            t=1
                            for a in range(3):
                                for b in range(a+1,3):
                                    if p[a]>p[b]: t=-t
                            return t
                        cols=[('d',2*es((I[0],I[1],R1[0]))*es((J[0],J[1],R2[0])),None)]
                    else: continue
                LL=[l1[i] for i in R1]; MM=[l2[j] for j in R2]
                base=sum(map(lw,LL))+sum(map(lw,MM)); n=(w2-base)
                if n<0 or n%2: continue
                n//=2
                # distribute n derivatives on LL
                def rec(i,rem,cur,cc):
                    if i==len(LL):
                        if rem: return
                        for (cn,cv,idx) in cols: add_out(vec,(cn,idx),cur+MM,cc*cv%P)
                        return
                    rng=[rem] if i==len(LL)-1 else range(rem+1)
                    for q in rng:
                        for l,v in taylor(LL[i],x,q).items(): rec(i+1,rem-q,cur+[l],cc*v%P)
                if LL: rec(0,n,[],co*s%P)
                elif n==0:
                    for (cn,cv,idx) in cols: add_out(vec,(cn,idx),MM,co*s*cv%P)
    return vec
def deriv(u,g):  # total derivative d_{g}, g=(g,g')
    out={}
    c,ls=u
    for i,l in enumerate(ls):
        cl,k,a,b=l
        add_out(out,c,list(ls[:i])+[(cl,k+1,a+(g[0]==0),b+(g[1]==0))]+list(ls[i+1:]),1)
    return out
def rand_field(tp):
    "random product field with random letter vectors would be dense; use random basis letters"
    ls=[random.choice(letters(*t)) for t in tp]
    m=len(ls)
    return (('d',None) if m==2 else ('e',None) if m==3 else ('p',random.randrange(3)),ls)
def basis(w2):
    keys=set(); 
    for tp in types(w2):
        m=len(tp)
        if m>4: continue
        for ls in itertools.product(*[letters(*t) for t in tp]):
            if m==2: vs=[('d',None)]
            elif m==3: vs=[('e',None)]
            else: vs=[('p',i) for i in range(3)]
            for c in vs:
                v={}; add_out(v,c,list(ls),1); v={k:a for k,a in v.items() if a}
                if v: yield v
class Rank:
    "rows of sparse vectors, rank modulo P"
    def __init__(s): s.idx={}; s.rows=[]; s.r=0; s.buf=[]
    def add(s,v):
        for k in v: s.idx.setdefault(k,len(s.idx))
        s.buf.append(v)
    def rank(s):
        n=len(s.idx); M=np.zeros((len(s.buf),n),dtype=np.int64)
        for i,v in enumerate(s.buf):
            for k,a in v.items(): M[i,s.idx[k]]=a%P
        return modrank(M)
def modrank(M):
    M=M.copy(); r=0; m,n=M.shape
    for c in range(n):
        piv=np.nonzero(M[r:,c])[0]
        if len(piv)==0: continue
        p=r+piv[0]
        if p!=r: M[[r,p]]=M[[p,r]]
        M[r]=M[r]*inv(int(M[r,c]))%P
        nz=np.nonzero(M[:,c])[0]; nz=nz[nz>r]
        if len(nz): M[nz]=(M[nz]-(M[nz,c][:,None]*M[r][None,:])%P)%P
        r+=1
        if r==m: break
    return r


# ------------------------------------------------------------------ tests
COUNT = 0


def ok(c, what):
    global COUNT
    COUNT += 1
    if not c:
        raise SystemExit("FAIL: " + what)


def eps3(p):
    a, b, c = p
    return (a - b) * (b - c) * (c - a) // 2


def rank_mod(rows):
    return modrank(np.array([[int(v) % P for v in r] for r in rows], dtype=np.int64))


def test_colors():
    """Invariants of SO(3); each has a factor delta for five and six indices; the box."""
    def delta_eps(m):
        out = []
        if m % 2 == 0:
            def pairs(s):
                if not s:
                    yield ()
                    return
                for j in s[1:]:
                    for q in pairs([x for x in s[1:] if x != j]):
                        yield ((s[0], j),) + q
            for q in pairs(list(range(m))):
                out.append([int(all(c[i] == c[j] for i, j in q)) for c in itertools.product(range(3), repeat=m)])
            return out
        for tr in itertools.combinations(range(m), 3):
            for pr in itertools.combinations([i for i in range(m) if i not in tr], 2):
                if m == 5:
                    out.append([eps3([c[i] for i in tr]) * int(c[pr[0]] == c[pr[1]])
                                for c in itertools.product(range(3), repeat=5)])
        return out
    # dimension of the invariants by characters: multiplicity of spin 0 in 1^m
    def dim(m):
        mult = {0: 1}
        for _ in range(m):
            new = {}
            for j, v in mult.items():
                for k in range(abs(j - 1), j + 2):
                    new[k] = new.get(k, 0) + v
            mult = new
        return mult.get(0, 0)
    ok([dim(m) for m in (2, 3, 4, 5, 6)] == [1, 1, 3, 6, 15], "number of invariants")
    ok(rank_mod(delta_eps(5)) == 6, "delta times epsilon spans for m=5")
    for m in (4, 5):
        idx = {c: i for i, c in enumerate(itertools.product(range(3), repeat=m))}
        for v in delta_eps(m):
            for e in range(3):  # sum over the positions of the generator e
                ok(all(sum(eps3((e, c[i], b)) * v[idx[c[:i] + (b,) + c[i + 1:]]] for i in range(m) for b in range(3)) == 0
                       for c in idx), "the tensors are invariant")
    ok(rank_mod(delta_eps(6)) == 15, "delta delta delta spans for m=6")
    dd = delta_eps(4)
    ok(rank_mod(dd) == 3, "three invariants for m=4")
    ee = [[sum(eps3((c[p[0]], c[p[1]], e)) * eps3((c[p[2]], c[p[3]], e)) for e in range(3))
           for c in itertools.product(range(3), repeat=4)] for p in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))]
    ok(rank_mod(ee) == 2, "epsilon epsilon spans two dimensions")
    sym = [sum(x) for x in zip(*dd)]
    ok(all(sum(a * b for a, b in zip(e, sym)) == 0 for e in ee), "epsilon epsilon is orthogonal to the symmetric tensor")
    ok(rank_mod(ee + [sym]) == 3, "together they span")
    T = [[[eps3((a, b, c)) for c in range(3)] for b in range(3)] for a in range(3)]
    box = []
    for c in itertools.product(range(3), repeat=4):
        m = [[int(i == j) for j in range(3)] for i in range(3)]
        for a in c:
            m = [[sum(m[i][k] * T[a][k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        box.append(sum(m[i][i] for i in range(3)))
        ok(box[-1] == int(c[0] == c[1]) * int(c[2] == c[3]) + int(c[0] == c[3]) * int(c[1] == c[2]), "trace of four generators")
    ok(sum(a * b for a, b in zip(box, sym)) == 30, "projection of the box")
    ok(sum(a * a for a in sym) == 45, "norm of the symmetric tensor")


def test_box():
    """Wick contraction of the four cubic fields: only the box, color symmetric part not zero."""
    # field i carries the spin component s_i; lines only between {1,2} and {3,4}; order Y1 Y2 Y3 Y4 with spins 1,3,2,4
    spin = (1, 3, 2, 4)
    prop4 = {(1, 3): Fr(2), (1, 4): Fr(3), (2, 3): Fr(5), (2, 4): Fr(7)}  # any numbers, one for each pair
    legs = [(y, l) for y in range(4) for l in range(3)]
    out = {}
    graphs = set()
    # choose four disjoint pairs between different fields, connected
    def rec(rem, pairs):
        if len(pairs) == 4:
            conn = {0}
            for _ in range(4):
                for a, b in pairs:
                    if a[0] in conn or b[0] in conn:
                        conn |= {a[0], b[0]}
            if len(conn) == 4:
                yield tuple(pairs)
            return
        for i, a in enumerate(rem):
            for b in rem[i + 1:]:
                sa, sb = spin[a[0]], spin[b[0]]
                if a[0] != b[0] and (min(sa, sb), max(sa, sb)) in prop4 and (not pairs or a > pairs[-1][0]):
                    yield from rec([x for x in rem if x not in (a, b)], pairs + [(a, b)])
    n = other = 0
    for pr in rec(legs, []):
        opened = [l for l in legs if all(l not in p for p in pr)]
        if sorted(spin[l[0]] for l in opened) != [1, 2, 3, 4]:
            other += 1
            continue
        n += 1
        graphs.add(tuple(sorted((a[0], b[0]) for a, b in pr)))
        order = [legs.index(x) for p in pr for x in p] + [legs.index(x) for x in opened]
        s = 1
        for i in range(12):
            for j in range(i + 1, 12):
                if order[i] > order[j]:
                    s = -s
        val = Fr(s)
        for a, b in pr:
            sa, sb = spin[a[0]], spin[b[0]]
            val *= prop4[(sa, sb)] if sa < sb else -prop4[(sb, sa)]
        # colors: epsilon at each field, a delta for each pair; project on the symmetric tensor by the box formula
        lab = {}
        for k, (a, b) in enumerate(pr):
            lab[a] = lab[b] = ("line", k)
        for l in opened:
            lab[l] = ("open", l[0])
        key = tuple(tuple(lab[(y, l)] for l in range(3)) for y in range(4))
        out[key] = out.get(key, 0) + val
    ok(graphs == {((0, 1), (0, 3), (1, 2), (2, 3))}, "the only graph is the box")
    def color(key):
        tot = 0
        for c in itertools.product(range(3), repeat=4):
            w = int(c[0] == c[1]) * int(c[2] == c[3]) + int(c[0] == c[2]) * int(c[1] == c[3]) + int(c[0] == c[3]) * int(c[1] == c[2])
            if not w:
                continue
            sub = 0
            for e in itertools.product(range(3), repeat=4):
                t = 1
                for y in range(4):
                    t *= eps3([e[x[1]] if x[0] == "line" else c[x[1]] for x in key[y]])
                    if not t:
                        break
                sub += t
            tot += w * sub
        return tot
    total = sum(v * color(k) for k, v in out.items())
    ok(other > 0, "graphs with other open letters exist")
    ok(n == 3 ** 4 * 2 ** 4, "number of contractions")
    sym = lambda c: (c[0] == c[1]) * (c[2] == c[3]) + (c[0] == c[2]) * (c[1] == c[3]) + (c[0] == c[3]) * (c[1] == c[2])
    # trees with four open gluinos: epsilon-epsilon, also with a delta in the line; three-letter fields only
    for sig in itertools.permutations(range(4)):
        tot = 0
        for c in itertools.product(range(3), repeat=4):
            d = [c[i] for i in sig]
            tot += sym(c) * sum(eps3((d[0], d[1], e)) * eps3((e, d[2], d[3])) for e in range(3))
        ok(tot == 0, "a tree of three-letter fields has no color symmetric part")
    ok(abs(total) == n * 30 * 2 * 3 * 5 * 7, "all contractions add up")


CLASS = (0, 1, 2, 3)
DUAL = {0: 1, 1: 0, 2: 3, 3: 2}


def test_letters():
    """Numbers of on-shell letters, and the jets of a contraction determine the letter."""
    for k in range(6):
        ok([len(letters(c, k)) for c in CLASS] == [(k + 1) * (k + 2)] * 2 + [(k + 1) * (k + 3)] * 2, "number of letters")
    # the contraction: derivatives, translation invariance, field equations
    raised = lambda l, g, h: (l[0], l[1] + 1, l[2] + (g == 0), l[3] + (h == 0))
    for c in CLASS:
        for a in range(3):
            for b in range(3):
                for l in letters(c, a):
                    m = random.choice(letters(DUAL[c], b))
                    x = [random.randrange(1, P) for _ in range(4)]
                    poly, p = prop(l, m)
                    v = [random.randrange(1, P) for _ in range(4)]
                    lhs = sum(v[i] * ev((pmul_d(poly, i, p), p + 1), x) for i in range(4)) % P
                    rhs = sum(co * ev(prop(q, m), x) for q, co in taylor(l, v, 1).items()) % P
                    ok(lhs == rhs, "derivative of a contraction")
                    for g in (0, 1):
                        for h in (0, 1):
                            ok((ev(prop(raised(l, g, h), m), x) + ev(prop(l, raised(m, g, h)), x)) % P == 0, "translation invariance")
        # curl of the first spinor index of the undifferentiated field
        for m in letters(DUAL[c], 0):
            x = [random.randrange(1, P) for _ in range(4)]
            up = NS[c] > 0
            for o in (0, 1):
                for rest in range(max(NS[c], NT[c])):
                    tot = 0
                    for g in (0, 1):
                        a = (1 - g == 0) + rest  # the field carries the other index
                        base = (c, 0, a, 0) if up else (c, 0, 0, a)
                        poly, p = prop(base, m)
                        var, co = dvar[(g, o) if up else (o, g)]
                        tot += (1 if g == 0 else -1) * co * ev((pmul_d(poly, var, p), p + 1), x)
                    ok(tot % P == 0, "field equation of a contraction")
    for c in CLASS:
        for b in range(4):
            for k in (b, b + 1, b + 2):
                if k > 4:
                    continue
                x = [random.randrange(1, P) for _ in range(4)]
                m = [[ev(prop(z, l), x) for l in letters(c, b)] for z in letters(DUAL[c], k)]
                ok(rank_mod(m) == len(letters(c, b)), "jets of a contraction")
            if b:
                m = [[ev(prop(z, l), x) for l in letters(c, b)] for z in letters(DUAL[c], b - 1)]
                ok(rank_mod(m) < len(letters(c, b)), "lower jets are not enough")


def free_span(w2, n):
    base = Rank()
    if w2 < 12:
        for v in basis(w2):
            base.add(v)
        dim = base.rank()
    else:
        blocks = {}
        for v in basis(w2):
            k = next(iter(v))
            blocks.setdefault(tuple(sorted(l[:2] for _, l in k)), []).append(v)
        dim = 0
        for vs in blocks.values():
            r = Rank()
            for v in vs:
                r.add(v)
            dim += r.rank()
    rows = Rank()
    for tp in types(w2 - 2):
        for _ in range(140):
            u = rand_field(tp)
            for g in ((0, 0), (0, 1), (1, 0), (1, 1)):
                rows.add(deriv(u, g))
    der = rows.rank()
    ty = {v: types(v) for v in range(6, w2)}
    pairs = [(x, y) for x in ty for y in ty if x + y >= w2 + 2 and (x + y - w2) % 2 == 0]
    cnt = 0
    while cnt < n:
        a, b = random.choice(pairs)
        x = [random.randrange(1, P) for _ in range(4)]
        v = ope(rand_field(random.choice(ty[a])), rand_field(random.choice(ty[b])), x, w2)
        v = {k: c for k, c in v.items() if c}
        if v:
            rows.add(v)
            cnt += 1
    return dim, der, rows


def test_free_span():
    """Lemma 5 by exact ranks at the weights 5, 11/2 and 6."""
    for w2, n, want in ((10, 3500, 318), (11, 6000, 636)):
        dim, der, rows = free_span(w2, n)
        ok(dim == want, "dimension of the on-shell fields")
        ok(der < dim, "derivatives do not span")
        ok(rows.rank() == dim, "pairs of lower fields span at weight %s" % (w2 / 2))
    dim, der, rows = free_span(12, 7500)
    ok(dim == 1253, "dimension at weight 6")
    ok(rows.rank() == dim - 1, "pairs miss one field at weight 6")
    s = {}
    for i in range(3):
        add_out(s, ("p", i), [(0, 0, 1, 0), (0, 0, 0, 0), (1, 0, 0, 1), (1, 0, 0, 0)], 1)
    rows.add({k: a for k, a in s.items() if a})
    ok(rows.rank() == dim, "the missing one is the color symmetric field")


def test_cases():
    """The inequalities in the proof of Lemma 5; weights are doubled."""
    def dx(k):
        return (k + 1) * (k + 2)
    def df(k):
        return (k + 1) * (k + 3)
    ok(all(dx(k) == len(letters(0, k)) == len(letters(1, k)) and df(k) == len(letters(2, k)) == len(letters(3, k)) for k in range(6)),
       "numbers of letters in both tests agree")
    # two letters
    for g in range(1, 12):
        for name, w, w1, w2 in (("FX", 7 + 2 * g, 7, 6 + 2 * g), ("XX", 6 + 2 * g, 7, 7 + 2 * (g - 1)), ("FF", 8 + 2 * g, 7, 7 + 2 * g)):
            if w >= 10:
                ok(w1 < w and w2 < w and w1 + w2 >= w + 2, "two letters " + name)
        if g >= 3:
            w = 6 + 2 * g
            ok(10 < w and 6 + 2 * (g - 1) < w and 10 + 6 + 2 * (g - 1) >= w + 2 and 10 + 2 * (g - 1) > w, "two letters X+X-")
    # more letters: all lists of the four classes 0..3 (X+, X-, F+, F-) and low levels
    fail = 0
    for m in range(3, 14):
        if m < 7:
            syms = [(c, k) for c in CLASS for k in range(3 if c < 2 else 2)]
        elif m < 10:
            syms = [(c, k) for c in CLASS for k in range(2 if c < 2 else 1)]
        else:
            syms = [(0, 0), (1, 0), (0, 1), (2, 0), (3, 0)]
        wt = {s: W2[s[0]] + 2 * s[1] for s in syms}
        for ls in itertools.combinations_with_replacement(syms, m):
            w = sum(wt[s] for s in ls)
            if w < 10:
                continue
            lam = max(wt[s] for s in ls)
            for l1 in sorted({s for s in ls if wt[s] == lam}):
                rest = list(ls)
                rest.remove(l1)
                gluino, g = l1[0] < 2, l1[1]
                found = False
                for c in CLASS if gluino else CLASS[:2]:
                    levels = [h for h in range(8) if W2[c] + 2 * h < lam]
                    if not levels:
                        continue
                    h = levels[-1]
                    if sum(s[0] == c for s in rest) >= (dx(h) if c < 2 else df(h)):
                        continue
                    found = True
                    n = next(n for n in range(9) if W2[DUAL[c]] + 2 * n > lam)
                    w1, w2 = W2[DUAL[c]] + 2 * n + W2[l1[0]], w - lam + W2[c] + 2 * h
                    ok(n > h and w1 < w and w2 < w and w1 + w2 >= w + 2, "case one, dimensions")
                    ok(lam - W2[l1[0]] == 2 * g and W2[DUAL[c]] + 2 * n + w - W2[l1[0]] >= w, "case one, terms")
                if found:
                    continue
                fail += 1
                ok(m > 3, "three letters are in case one")
                if gluino and g:
                    ok(m - 1 >= 2 * g * (2 * g + 3), "count for gluinos")
                elif gluino:
                    ok(all(s in ((0, 0), (1, 0)) for s in ls), "only level zero")
                else:
                    ok(m - 1 >= 2 * (g + 1) * (g + 2), "count for curvatures")
                if m == 4:
                    ok(w == 12 and gluino and g == 0, "four letters outside case one")
                    continue
                z = lam + 1
                for two in {tuple(sorted(t)) for t in itertools.combinations(rest, 2)}:
                    a = lam + wt[two[0]] + wt[two[1]]
                    ok(a > z and w - a > z and a + z < w and w - a + z < w and w + 2 * z >= w + 2, "case two, dimensions")
                    ok(w + 2 * z - 2 * lam > w and w + z - lam > w, "case two, other lines")
    ok(fail > 10, "case two occurs")


def test_exponents():
    """Exponents in (15) and in the final power; epsilon = 1/100."""
    e = Fr(1, 100)
    def check(w, om):
        k = max(len(i) for i in om)
        full = tuple(range(k))
        th = {i: om[i] + 1 - e * (2 * len(i) - 1) for i in om}
        def parts(s):
            if not s:
                yield []
                return
            for r in range(len(s)):
                for c in itertools.combinations(s[1:], r):
                    b = (s[0],) + c
                    for q in parts(tuple(x for x in s if x not in b)):
                        yield [b] + q
        for i in om:
            ok(om[i] + Fr(1, 2) < th[i] <= om[i] + 1 - e, "range of the exponent")
            ok(om[i] < w or i == full, "counterfields are lower fields")
            for p in parts(i):
                if len(p) > 1:
                    ok(sum(th[b] for b in p) >= th[i] + e, "forcing")
                    ok(sum(th[b] - e / 2 for b in p) >= th[i] - e / 2, "weights are submultiplicative")
        t = th[full]
        # number of cells, lift, seminorm of the thin fields
        ok(4 + (w - 4 + e) - (t - e / 2) + 3 * e < -Fr(4, 5), "final power")
    for w2 in range(10, 30):
        for a in range(6, w2):
            for b in range(6, w2):
                if a + b >= w2 + 2 and (a + b - w2) % 2 == 0:
                    check(Fr(w2, 2), {(0,): Fr(a, 2) - 1, (1,): Fr(b, 2) - 1, (0, 1): Fr(w2, 2)})
    om = {}
    for r in range(1, 5):
        for i in itertools.combinations(range(4), r):
            om[i] = {1: Fr(7, 2), 2: Fr(5), 3: Fr(11, 2), 4: Fr(6)}[r]
    check(Fr(6), om)


def test_tuning():
    """A finite model of Lemma 1 in exact arithmetic."""
    L = 64
    for trial in range(6):
        ws = [3, 4, 5, 6][: 2 + trial % 3]
        w, n, q = ws[-1], len(ws), 2
        steps = 7
        rnd = lambda: Fr(random.randint(-8, 8), 4)
        Ts, Bs = [], []
        th = w + 1 - Fr(1, 4)
        for s in range(steps):
            T = [[Fr(0)] * (n + q) for _ in range(n + q)]
            for j in range(n):
                for i in range(n + q):
                    c = Fr(1) if i == j else rnd() / 4 if i > j else rnd() / L
                    T[i][j] = c / L ** ws[j]
            for j in range(n, n + q):
                for i in range(n + q):
                    T[i][j] = rnd() / L ** (w + 1)
            Ts.append(T)
            Bs.append([rnd() * Fr(1, 2 ** int(6 * th * (s + 1))) for _ in range(n + q)])
        mul = lambda T, v: [sum(a * b for a, b in zip(r, v)) for r in T]
        size = lambda v: max(abs(x) for x in v)
        def run(v, forced=True):
            out = [v]
            for T, B in zip(Ts, Bs):
                v = mul(T, v)
                if forced:
                    v = [a + b for a, b in zip(v, B)]
                out.append(v)
            return out
        # lifts D_s with readings one, matrices M_s
        D = [[Fr(int(i == j)) for j in range(n)] for i in range(n + q)]
        Ds, Ms = [D], []
        for T in Ts:
            TD = [[sum(T[i][k] * D[k][j] for k in range(n + q)) for j in range(n)] for i in range(n + q)]
            M = TD[:n]
            Mi = inverse(M)
            D = [[sum(TD[i][k] * Mi[k][j] for k in range(n)) for j in range(n)] for i in range(n + q)]
            Ds.append(D)
            Ms.append(M)
            ok(max(abs(x) for r in D for x in r) <= 8, "lifts stay bounded")
        def functional(v, forced=True):
            c = v[:n]
            Q = [Fr(0)] * n + [a - b for a, b in zip(v[n:], mul(Ds[0], c)[n:])]
            Q = [a - b for a, b in zip(v, mul(Ds[0], c))]
            l = c[:]
            Pi = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
            for s, T in enumerate(Ts):
                y = mul(T, Q)
                if forced:
                    y = [a + b for a, b in zip(y, Bs[s])]
                z = y[:n]
                Q = [a - b for a, b in zip(y, mul(Ds[s + 1], z))]
                Pi = matmul(Pi, inverse(Ms[s]))
                l = [a + b for a, b in zip(l, mul(Pi, z))]
            return l
        lam = [functional([Fr(int(i == j)) for i in range(n)] + [rnd() for _ in range(q)], False) for j in range(n)]
        # the linear part on pure readings
        vecs = [[Fr(int(i == j)) for i in range(n)] + [rnd() for _ in range(q)] for j in range(n)]
        lam = [functional(v, False) for v in vecs]
        A = [[lam[j][i] for j in range(n)] for i in range(n)]
        start = [rnd() for _ in range(n + q)]
        d = mul(inverse(A), functional(start))
        tuned = [a - sum(d[j] * vecs[j][i] for j in range(n)) for i, a in enumerate(start)]
        ok(size(functional(tuned)) == 0, "tuning")
        out = run(tuned)
        for s in range(1, steps + 1):
            ok(size(out[s]) <= 4000 * Fr(1, 2 ** int(6 * th * s)), "tuned arrays decay")
        out = run([a + b for a, b in zip(tuned, vecs[0])])
        ok(size(out[steps]) > Fr(1, 100) * Fr(1, L ** (ws[0] * steps)), "without tuning they decay like the lowest weight")


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def inverse(A):
    n = len(A)
    M = [list(r) + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c])
        M[c], M[p] = M[p], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                M[r] = [a - M[r][c] * b for a, b in zip(M[r], M[c])]
    return [r[n:] for r in M]


# polynomials in several variables: dict exponent tuple -> coefficient
def padd(a, b, c=1):
    o = dict(a)
    for k, v in b.items():
        o[k] = o.get(k, 0) + c * v
        if not o[k]:
            del o[k]
    return o


def pmul(a, b):
    o = {}
    for k, v in a.items():
        for l, u in b.items():
            m = tuple(x + y for x, y in zip(k, l))
            o[m] = o.get(m, 0) + u * v
    return {k: v for k, v in o.items() if v}


def pd(a, i):
    o = {}
    for k, v in a.items():
        if k[i]:
            m = list(k)
            m[i] -= 1
            o[tuple(m)] = o.get(tuple(m), 0) + v * k[i]
    return o


def heat(f, C, t):
    """exp(t/2 d C d) f"""
    n = len(C)
    out, cur, j = dict(f), f, 0
    while cur:
        j += 1
        new = {}
        for a in range(n):
            for b in range(n):
                if C[a][b]:
                    new = padd(new, pd(pd(cur, a), b), Fr(t) * C[a][b] / 2)
        cur = {k: v / j for k, v in new.items()}
        out = padd(out, cur)
    return out


def subst(f, A):
    """f(A x)"""
    n, m = len(A), len(A[0])
    lin = [{tuple(int(i == j) for i in range(m)): A[r][j] for j in range(m) if A[r][j]} for r in range(n)]
    out = {}
    for k, v in f.items():
        t = {(0,) * m: v}
        for r in range(n):
            for _ in range(k[r]):
                t = pmul(t, lin[r])
        out = padd(out, t)
    return out


def test_flat_step():
    """Formula (11): the cumulants of a flat step are Wick polynomials of graphs connected by noise lines."""
    n = 2
    for trial in range(3):
        rnd = lambda: Fr(random.randint(-3, 3))
        A = [[rnd() for _ in range(n)] for _ in range(n)]
        def pos():
            B = [[rnd() for _ in range(n)] for _ in range(n)]
            return [[sum(B[i][k] * B[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
        Cs, N = pos(), pos()
        ACA = [[sum(A[i][k] * Cs[k][l] * A[j][l] for k in range(n) for l in range(n)) for j in range(n)] for i in range(n)]
        Ct = [[ACA[i][j] + N[i][j] for j in range(n)] for i in range(n)]
        def rp(dmax):
            return {k: Fr(random.randint(1, 4)) for k in itertools.product(range(dmax + 1), repeat=n) if 0 < sum(k) <= dmax}
        f = [rp(3), rp(2), rp(2)]
        F = [heat(x, Ct, -1) for x in f]
        step = lambda g: subst(heat(g, N, 1), A)
        m1 = [step(x) for x in F]
        for i in range(3):
            ok(padd(m1[i], heat(subst(f[i], A), Cs, -1), -1) == {}, "one label")
        m2 = {(i, j): step(pmul(F[i], F[j])) for i, j in ((0, 1), (0, 2), (1, 2))}
        k2 = {ij: padd(m2[ij], pmul(m1[ij[0]], m1[ij[1]]), -1) for ij in m2}
        m3 = step(pmul(pmul(F[0], F[1]), F[2]))
        k3 = m3
        for (i, j), k in (((0, 1), 2), ((0, 2), 1), ((1, 2), 0)):
            k3 = padd(k3, pmul(k2[(i, j)], m1[k]), -1)
        k3 = padd(k3, pmul(pmul(m1[0], m1[1]), m1[2]), -1)
        # graphs: product of copies on n*3 variables
        def lift(g, i, tot):
            return {tuple([0] * (n * i) + list(k) + [0] * (n * (tot - 1 - i))): v for k, v in g.items()}
        def line(g, i, j, C):
            new = {}
            for a in range(n):
                for b in range(n):
                    if C[a][b]:
                        new = padd(new, pd(pd(g, n * i + a), n * j + b), C[a][b])
            return new
        def merge(g, tot):
            o = {}
            for k, v in g.items():
                m = tuple(sum(k[n * i + a] for i in range(tot)) for a in range(n))
                o[m] = o.get(m, 0) + v
            return {k: v for k, v in o.items() if v}
        def graphs(idx):
            tot = len(idx)
            g0 = {(0,) * (n * tot): Fr(1)}
            for i, a in enumerate(idx):
                g0 = pmul(g0, lift(f[a], i, tot))
            prs = list(itertools.combinations(range(tot), 2))
            state = {((0,) * len(prs), (0,) * len(prs)): g0}
            res, todo = {}, dict(state)
            # apply lines in a fixed order, with the factorials
            def rec(p, g, nn, conn):
                nonlocal res
                if not g:
                    return
                if p == 2 * len(prs):
                    comp = {0}
                    for _ in range(tot):
                        for (i, j), c in zip(prs, conn):
                            if c and (i in comp or j in comp):
                                comp |= {i, j}
                    if len(comp) == tot:
                        res = padd(res, g)
                    return
                i, j = prs[p // 2]
                C = N if p % 2 == 0 else ACA
                r, cur = 0, g
                while cur:
                    rec(p + 1, cur, nn, conn + [r] if p % 2 == 0 else conn)
                    r += 1
                    cur = {k: v / r for k, v in line(cur, i, j, C).items()}
            rec(0, g0, 0, [])
            return heat(subst(merge(res, tot), A), Cs, -1)
        for ij in k2:
            ok(padd(k2[ij], graphs(ij), -1) == {}, "two labels")
        ok(padd(k3, graphs((0, 1, 2)), -1) == {}, "three labels")


def test_window():
    """The orders of growth used for the window, on the scale u = 1 + log log x."""
    for u in (10 ** 3, 10 ** 4, 10 ** 6):
        logP, logeps, logR, K = u ** 3, u ** 4, u ** 3.5, u ** 5
        ok(logP * 20 < logR and 9 * logR < logeps and 20 * logR * 9 < K, "window")


if __name__ == "__main__":
    t0 = time.time()
    for t in (test_colors, test_box, test_letters, test_cases, test_exponents, test_tuning, test_flat_step, test_window, test_free_span):
        c = COUNT
        random.seed(20261226)
        t()
        print("%-16s %6d comparisons  %5.1f s" % (t.__name__[5:], COUNT - c, time.time() - t0), flush=True)
    print("PASS", COUNT)
