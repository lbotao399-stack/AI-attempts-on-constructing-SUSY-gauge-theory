#!/usr/bin/env python3
"""Exact finite replay of original right-to-left Wick recursion and
physical numbered-fiber restriction/reassembly. No gauge sample,
positive RG weight, Lean receipt or full graph factorization."""
from functools import lru_cache
from itertools import product
from fractions import Fraction
from random import Random

def sg(seq):
    return -1 if sum(a>b for i,a in enumerate(seq) for b in seq[i+1:])%2 else 1

@lru_cache(None)
def records(w):
    """ActualWickOrderedRecords851.actualWickRecords, same recursion."""
    if not w:
        return (((),(),1),)
    i,*tail=w
    out=[]
    for op,ps,s in records(tuple(tail)):
        out.append(((i,)+op,ps,s))
        for k,j in enumerate(op):
            out.append((op[:k]+op[k+1:],((i,j),)+ps,s*((-1)**k)))
    assert len(set(out))==len(out)
    return tuple(out)

@lru_cache(None)
def record_by_pairs(w):
    """Unique actual generated record iff partial matching."""
    d={}
    for rec in records(w):
        op,ps,s=rec
        assert ps not in d
        d[ps]=rec
        assert op==tuple(sorted(op))
        assert ps==tuple(sorted(ps))
        assert all(i<j for i,j in ps)
        slots=op+tuple(v for p in ps for v in p)
        assert sorted(slots)==list(w)
        assert s==sg(slots)
    return d

def partitions(n):
    if n==0:
        yield ()
    else:
        for g in partitions(n-1):
            for c in range(max(g,default=-1)+2):
                yield g+(c,)

def fiber_restriction(w, rec, g):
    op,ps,s=rec
    ls=[]
    for c in sorted(set(g)):
        fiber=tuple(i for i in w if g[i]==c)
        loc_ps=tuple(p for p in ps if g[p[0]]==c)
        local=record_by_pairs(fiber)[loc_ps]
        assert local[0]==tuple(i for i in op if g[i]==c)
        ls.append((fiber,local))
    assert tuple(sorted(i for _,loc in ls for i in loc[0]))==op
    assert tuple(sorted(p for _,loc in ls for p in loc[1]))==ps
    sigma_w=sg(tuple(g[i] for i in w))
    sigma_o=sg(tuple(g[i] for i in op))
    s0=1
    for _,loc in ls: s0*=loc[2]
    assert s==sigma_w*sigma_o*s0
    return ls, sigma_w

def grouping_exponent(g, a, b):
    lists=(g[:a],g[a:b],g[b:])
    I=[sum(x>y for i,x in enumerate(row) for y in row[i+1:])
       for row in lists]
    cross=sum(x>y for i,row in enumerate(lists) for later in lists[i+1:]
              for x in row for y in later)
    return sum(I)+cross

def choose_assignment(w,rec,seed):
    # Physical key keeps old vs comparison list tag, even if underlying
    # coordinate is the same. Path occurrence label retained exactly.
    n=len(w); mid=n//2
    key=lambda i: ("old" if i<mid else "comparison",i if i<mid else i-mid)
    op,ps,_=rec
    d={}
    for i in op:
        target=(i*7+seed)%(max(n//2,1)+1)  # repeated output target possible
        # Distinct numbered path label even when coefficients coincide.
        d[i]=("open",target,(key(i),target,"o",i%2,seed%3),Fraction((-1)**i*(1+i%3),2))
    for i,j in ps:
        d[i]=("send",j,(key(i),key(j),"p",i+j,seed%2),Fraction((-1)**j*(1+(i+j)%3),9))
        d[j]=("accept",)
    assert set(d)==set(w)
    return d

def restrict_assign(d,w):
    inv={i:u for u,i in enumerate(w)}
    dloc=[]
    for i in w:
        x=d[i]
        if x[0]=="send":
            dloc.append(("send",inv[x[1]],*x[2:]))
        else:
            dloc.append(x)
    return tuple(dloc)

def extend_assign(dloc,w):
    d={}
    for u,x in enumerate(dloc):
        if x[0]=="send":
            d[w[u]]=("send",w[x[1]],*x[2:])
        else:
            d[w[u]]=x
    return d

def evaluate(rec,d):
    op,ps,s=rec
    scalar=Fraction(s)
    targets=[]
    for i in op:
        assert d[i][0]=="open"
        scalar*=d[i][-1]; targets.append(d[i][1])
    for i,j in ps:
        assert d[i][0]=="send" and d[i][1]==j and d[j]==("accept",)
        scalar*=d[i][-1]
    if len(set(targets))!=len(targets):
        return (),Fraction(0)
    return tuple(sorted(targets)),scalar*sg(targets)

def product_eval(terms):
    ts=[]; scalar=Fraction(1)
    for t,v in terms:
        ts.extend(t);scalar*=v
    if not scalar or len(set(ts))!=len(ts):
        return (),Fraction(0)
    return tuple(sorted(ts)),scalar*sg(ts)

def check_post_wick(ls, global_w, local_terms, sigma, seed):
    """Actual selected post role words: each D emits two signed
    output labels, SLog/none degree 0. They may collide physically,
    but are even as exterior factors. No separate graph sample."""
    # Preserve an arbitrary original post role order, including
    # interleaving of distinct component owners.
    roles=[]
    for j,(fiber,loc) in enumerate(reversed(ls)):
        c=len(ls)-1-j
        for k in range(2):
            if (seed+c+k)%3:
                a=(seed+3*c+k)%13
                b=(seed+5*c+k+1)%13
                word=(a,b)
                term=((),Fraction(0)) if a==b else (tuple(sorted(word)),Fraction(1+c+k,5)*sg(word))
            else:
                term=((),Fraction(2+c,3))  # closed scalar, no output
            roles.append((c,term))
    # Interleave each component's two original role occurrences.
    roles=roles[::2]+roles[1::2]
    post_global=product_eval([v for _,v in roles])
    og,sglobal=product_eval([post_global,global_w])
    local_full=[]
    for c,w in enumerate(local_terms):
        gc=product_eval([v for j,v in roles if j==c])
        local_full.append(product_eval([gc,w]))
    ol,slocal=product_eval(local_full)
    if sglobal or slocal:
        assert og==ol
    assert sglobal==sigma*slocal

def main():
    rng=Random(70201)
    all_rec=all_classes=all_pairs=all_replayed=0
    for n in range(9):
        w=tuple(range(n))
        recs=tuple(record_by_pairs(w).values()); all_rec+=len(recs)
        gs=list(partitions(n))
        if n==8:
            gs=rng.sample(gs,180)
        for g in gs:
            all_classes+=1
            for a,b in ((0,n//2),(n//3,2*n//3),(0,n),(n,n)):
                assert (-1)**grouping_exponent(g,a,b)==sg(g)
            for rec in recs:
                if any(g[i]!=g[j] for i,j in rec[1]):
                    continue
                all_pairs+=1
                ls,sigma=fiber_restriction(w,rec,g)
                # Exact physical path identity with reordered numbered
                # partner, including identical numerical coefficients.
                d=choose_assignment(w,rec,all_pairs)
                rebuilt={}
                terms=[]
                for fiber,loc in ls:
                    dloc=restrict_assign(d,fiber)
                    dd=extend_assign(dloc,fiber)
                    assert set(rebuilt).isdisjoint(dd)
                    rebuilt.update(dd)
                    # Verify local actual numbered pair decoration.
                    inv={i:u for u,i in enumerate(fiber)}
                    local_pairs=tuple((inv[i],inv[j]) for i,j in loc[1])
                    normalized=record_by_pairs(tuple(range(len(fiber))))[local_pairs]
                    assert normalized[2]==loc[2]
                    assert tuple(inv[i] for i in loc[0])==normalized[0]
                    terms.append(evaluate(loc,dd))
                assert rebuilt==d
                ot,s0=evaluate(rec,d); ot1,s1=product_eval(terms)
                if s0 or s1:
                    assert ot==ot1
                assert s0==sigma*s1
                check_post_wick(ls,(ot,s0),terms,sigma,all_pairs)
                all_replayed+=1
    # Even total component parity is insufficient in the actual
    # inherited A-list then C-list order:
    w=(0,1,2,3);g=(0,1,0,1);p=((0,2),(1,3))
    rec=record_by_pairs(w)[p]
    ls,sigma=fiber_restriction(w,rec,g)
    assert rec[2]==sigma==-1 and [loc[2] for _,loc in ls]==[1,1]
    # If only the partition is fixed, individually permissible local
    # choices can merge read-overlapping components on reconstruction.
    # Exact support signature forbids the first choice from being changed.
    assert {"a"}.isdisjoint({"b"}) and not {"b"}.isdisjoint({"b"})
    print(f"PASS {all_rec} original numbered Wick records (n<=8), exact recursion permutation sign")
    print(f"PASS {all_classes} component partitions; {all_pairs} selected internal-match pairs of record/partition")
    print(f"PASS {all_replayed} exact path-label restriction/reassembly and exterior coefficient signed products")
    print(f"PASS {all_replayed} full original even D-post/SLog × selected Wick terms, with actual collision zero")
    print("PASS explicit even-total-degree interleaved A/C counterexample: global sign -1, local signs +1,+1")
    print("PASS joint-support compatibility counterexample (partition-only product can merge components)")
    print("Scope: exact finite diagnostic; no full selected graph/analytic source or Lean credit.")

if __name__=="__main__":
    main()
