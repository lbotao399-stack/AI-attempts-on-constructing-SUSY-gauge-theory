"""Exact combined odd + exceptional flag packing regression of Expansion Lemma 2.
This is an independent finite witness/check, not an analytic or all-size proof."""
from fractions import Fraction as Fr
from itertools import combinations
from random import Random
import importlib.util, pathlib
suffix = pathlib.Path('n1/research/overlap_adjoint_20261205/check_overlap_schedule_expansion_dec27.py')
source = next(p for a in pathlib.Path(__file__).resolve().parents
              for p in (a / suffix, a / 'np-hankel-index-check' / suffix) if p.is_file())
spec=importlib.util.spec_from_file_location('original_checker', source)
o=importlib.util.module_from_spec(spec); spec.loader.exec_module(o)
N=frozenset()
ONE={(N,N,N):Fr(1)}
def add(a,b): return o.add(a,b)
def mul(a,b,par,wrong=False):
    out={}
    for (s,t,x),u in a.items():
        for (r,v,y),w in b.items():
            if s&r or t&v or x&y: continue
            lo=s&par; ro=r&par
            inv=sum(i>j for i in lo for j in ro)+sum(i>j for i in x for j in y)
            if not wrong: inv+=len(x)*len(ro)
            key=(s|r,t|v,x|y)
            out[key]=out.get(key,0)+(-1)**inv*u*w
    return {k:c for k,c in out.items() if c}
def prod(polys,par):
    value=ONE
    for p in polys: value=mul(value,p,par)
    return value
def exp(a,par):
    result=power=ONE
    for n in range(1,5):
        power={k:v/n for k,v in mul(power,a,par).items()}
        result=add(result,power)
    return result
def forget(a):
    out={}
    for (s,t,x),v in a.items(): out[(s,x)]=out.get((s,x),0)+v
    return {k:c for k,c in out.items() if c}
def tag(a,c,full):
    return {(s, t if s==full else t|{c},x):v for (s,t,x),v in a.items()}
def random_model(rng,par):
    regular,exceptional=o.random_model(rng)
    def coeff(s,v):
        k=len(s&par)%2
        x=frozenset(rng.sample(range(8),k if k else rng.choice((0,2))))
        # Exactly homogeneous field parity; η*coefficient total even.
        return {(s,N,x):v}
    return [(x,s,coeff(s,v)) for x,s,v in regular],[(x,j,s,coeff(s,v)) for x,j,s,v in exceptional]
def choices(regular,rest,par):
    out=[(N,N,ONE)]
    for s in o.subsets(rest):
        for blocks in o.partitions(sorted(s)):
            terms=[(N,ONE)]
            for j in blocks:
                terms=[(x|y,mul(a,b,par)) for x,a in terms for y,i,b in regular if i==j]
            out += [(s,x,a) for x,a in terms if a]
    return out
def collected(regular,exceptional,par,broken=False):
    out=[]
    def finish(chosen):
        inner={0:[],1:[]}; members=[]
        for x,j,s,a in chosen:
            c=o.cell_of(s)
            if c is None: members.append((x,j,N,a, bool(s)))
            else: inner[c].append((x,j,s,a))
        families=[[]]
        for c,entries in inner.items():
            if not entries: continue
            root,own=o.CELLS[c]
            marked=[i for x,j,s,a in entries for i in s]
            if len(marked)!=len(set(marked)): return
            clumps=[]
            for s,sites,a in choices(regular,own-set(marked),par):
                a=prod([a]+[b for x,j,k,b in entries],par)
                if not a: continue
                x=frozenset([root])|sites|frozenset(i for e in entries for i in e[0])
                j=frozenset(i for e in entries for i in e[1])
                clumps.append((x,j,sites,tag(a,c,own),True))
            families=[f+[a] for f in families for a in clumps]
        for f in families:
            group=members+f; reached={0}; todo=[0]
            while todo:
                m=todo.pop()
                for n in range(len(group)):
                    if n not in reached and group[m][0]&group[n][0]:
                        reached.add(n); todo.append(n)
            if len(reached)<len(group):continue
            if broken and len(group)>1 and any(not g[4] for g in members):continue
            total=prod([g[3] for g in group],par)
            if not total:continue
            x,j,good=(frozenset(v for g in group for v in g[n]) for n in range(3))
            out.append((x,j,good,total))
    def rec(n,chosen,used):
        if chosen:finish(chosen)
        for m in range(n,len(exceptional)):
            if not exceptional[m][0]&used:
                rec(m+1, chosen+[exceptional[m]],used|exceptional[m][0])
    rec(0,[],N)
    return out
def packing(entries,flags,par):
    usable=[e for e in entries if e[1]<=flags and not e[2]&flags]
    def rec(rest,used):
        if not rest:return ONE
        first=min(rest); out={}
        for x,j,g,a in usable:
            if first in j and not x&used and j<=rest:
                out=add(out,mul(a,rec(rest-j,used|x),par))
        return out
    return rec(flags,N)
def main():
    checks=bad=odd_terms=0
    for i,odd in enumerate(({0,1,2,3},{0,2},{1,2,3},{0},{1,3})):
      par=frozenset(odd)
      for seed in (31,157):
        reg,exc=random_model(Random(seed+i),par)
        plain=[(x,j,N,a) for x,j,s,a in exc]
        new=collected(reg,exc,par)
        wrong=collected(reg,exc,par,True)
        for k in range(7):
          for flags in map(frozenset,combinations(o.SITES,k)):
            l=r={}
            for x,s,a in reg:
                if not x&flags:
                    l=add(l,a)
                    if o.cell_of(s) is None:r=add(r,a)
            for c,(_,own) in enumerate(o.CELLS):
                for s,x,a in choices(reg,own,par):
                    if s and not x&flags:r=add(r,tag(a,c,own))
            lv=forget(mul(exp(l,par),packing(plain,flags,par),par))
            rv=forget(mul(exp(r,par),packing(new,flags,par),par))
            assert lv==rv, (par,seed,flags,lv,rv)
            bad+=lv!=forget(mul(exp(r,par),packing(wrong,flags,par),par))
            odd_terms+=sum(bool(s&par) and bool(x) for s,x in lv)
            checks+=1
    # Exact binary sign control: two sorted odd η entries need minus
    par=frozenset([0,1])
    a={(frozenset([0]),N,frozenset([0])):Fr(1)}
    b={(frozenset([1]),N,frozenset([1])):Fr(1)}
    assert list(mul(a,b,par).values())==[-1] and list(mul(a,b,par,True).values())==[1]
    assert bad>10 and odd_terms>0
    print(f'PASS {checks} exact all-flag signed comparisons; {bad} broken clump counterexamples; {odd_terms} odd-source/field terms; missing-cross-sign control passes')
if __name__=='__main__':main()
