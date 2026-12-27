#!/usr/bin/env python3
"""Exact coefficient audit of #938 Lemma 2(a,c) and Eq. (6).
Run with the unmodified donor checker path as argv[1]. Pure Python standard library,
no import or execution of the donor. Rational table data read by AST. The jet algebra
uses odd exterior variables, even polynomial variables, commuting derivatives and
symmetric T under simultaneous exchange of undotted and dotted slots. Each variation
is even because the parameter itself is odd; integrated identities are proved by exact
integration by parts off the unique parameter e/E or w and vanishing every coefficient.
No analytic or Lemma 12 assertion.
"""
import ast, sys, hashlib
from fractions import Fraction as F
from itertools import product
from functools import cache
from collections import defaultdict
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions must be enabled')
# stdin argument source extracted from git blob
def parse(data):
    assert hashlib.sha1(b'blob %d\0'%len(data)+data).hexdigest()=='82ae13a7e521ce9ca34fec4b87de5ffbbdc65f8a'
    m={n.targets[0].id:n.value for n in ast.parse(data).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
    tables={k:ast.literal_eval(m[k]) for k in ['SOURCE','D_VECTOR','D_CHIRAL','D_MASS','VECTOR','CHIRAL','FIRST','SECOND','MASS','MASSBAR']}
    kind={kw.arg:ast.literal_eval(kw.value) for kw in m['KIND'].keywords}
    return tables,kind
# keys sorted variable tuples (name, u_bits tuple, d_bits tuple, sorted derivative directions)
# canonical Grassmann word. Both parity types have independent jets.
ODD=set('JKeEuUcClL')
def canon(seq):
    seq=list(seq)
    odds=[x for x in seq if x[0] in ODD]
    if len(odds)!=len(set(odds)):return None,0
    s=(-1)**sum(x>y for j,y in enumerate(odds) for x in odds[:j])
    return tuple(sorted(seq)),s
def add(a,b,c=1):
    out=a.copy()
    for x,v in b.items():
        out[x]=out.get(x,0)+c*v
        if not out[x]:del out[x]
    return out
def accum(out,b,c=1):
    for x,v in b.items():
        out[x]=out.get(x,0)+c*v
        if not out[x]:del out[x]
def mul(a,b):
    out={}
    for x,v in a.items():
        for y,w in b.items():
            key,s=canon(x+y)
            if s:
                out[key]=out.get(key,0)+s*v*w
                if not out[key]:del out[key]
    return out
def derivative(p,mu):
    out={}
    for mon,c in p.items():
        for i,(name,u,d,jet) in enumerate(mon):
            var=(name,u,d,tuple(sorted(jet+(mu,))))
            key,s=canon(mon[:i]+(var,)+mon[i+1:])
            if s:
                out[key]=out.get(key,0)+s*c
                if not out[key]:del out[key]
    return out
def derivs(p,ds):
    for d in ds:p=derivative(p,d)
    return p
def sym_T(u,d):
    assert len(u)==len(d)==2
    rev=(u[::-1],d[::-1])
    if rev<(u,d):return rev
    return (u,d)
def variable(name,u,d,ds=()):
    if name=='T':u,d=sym_T(u,d)
    return {((name,u,d,tuple(sorted(ds))),):F(1)}
def E(i,j):
    return (1 if (i,j)==(0,1) else -1 if (i,j)==(1,0) else 0)
@cache
def curl(name,u,d):
    out={}
    for x,y in [(0,1),(1,0)]:
        c=F(E(x,y),2)
        if name=='a':
            a,b=u
            accum(out,variable('A',(b,),(y,), (2*a+x,)),c)
            accum(out,variable('A',(a,),(y,), (2*b+x,)),c)
        else:
            a,b=d
            accum(out,variable('A',(y,),(b,), (2*x+a,)),c)
            accum(out,variable('A',(y,),(a,), (2*x+b,)),c)
    return out
@cache
def field(name,u,d):
    if name in 'ab':return curl(name,u,d)
    return variable(name,u,d)
@cache
def matchings(k):
    if k==0:return ((),)
    return tuple(((0,i),)+tuple((x+1,y+1) for x,y in a)+tuple((x+i+1,y+i+1) for x,y in b)
        for i in range(1,k,2) for a in matchings(i-1) for b in matchings(k-i-1))
@cache
def contracted(k,matching_index):
    m=matchings(k)[matching_index]; out=[]
    for t in product((0,1),repeat=len(m)):
        bits=[0]*k;sg=1
        for (i,j),x in zip(m,t):
            bits[i]=x;bits[j]=1-x;sg*=1-2*x
        out.append((tuple(bits),sg))
    return out
def splitword(text):
    return [(w[-1],len(w)-1) for w in text.split()]
def table_rows(table):
    for item in table.replace('\n',' ').split(';'):
        head,tail=item.strip().split('|')
        yield head,[(int(k),F(v)) for k,v in (z.split(':') for z in tail.split())]
def dims(word):return tuple(sum(KIND[name][axis]+k for name,k in word) for axis in (0,1))
def monomial_word(word,ups,downs):
    p={():F(1)}
    for name,k in word:
        a,b=KIND[name]
        ds=tuple(2*x+y for x,y in zip(ups[:k],downs[:k]))
        f=derivs(field(name,ups[k:k+a],downs[k:k+b]),ds)
        p=mul(p,f)
        if not p:break
        ups=ups[k+a:];downs=downs[k+b:]
    return p
def action(table):
    out={}
    for head,coeffs in table_rows(table):
        word=splitword(head); up,down=dims(word); nd=len(matchings(down))
        for k,c in coeffs:
            i,j=divmod(k,nd)
            for u,s in contracted(up,i):
                for d,t in contracted(down,j):
                    accum(out,monomial_word(word,u,d),c*s*t)
    return out
def rule(table):
    out={}
    for head,coeffs in table_rows(table):
        name,text=head.split('<');word=splitword(text)
        up,down=dims(word); a,b=KIND[name]
        nd=len(matchings(down+b))
        for k,c in coeffs:
            i,j=divmod(k,nd)
            for u,s in contracted(up+a,i):
                for d,t in contracted(down+b,j):
                    # output is raised by E2 on each index (the donor Rule.low)
                    uu=tuple(1-x for x in u[up:]);dd=tuple(1-x for x in d[down:])
                    sig=(-1)**sum(u[up:]+d[down:])
                    p=monomial_word(word,u[:up],d[:down])
                    key=(name,uu,dd)
                    accum(out.setdefault(key,{}),p,c*s*t*sig)
    return out
def combine(*rules):
    out={}
    for r in rules:
        for key,p in r.items():accum(out.setdefault(key,{}),p)
    return out
def truncate_h(p):
    return {mon:c for mon,c in p.items() if all(v[0]!='T' for v in mon)}
def vary(a,r,drop_h=True):
    out={}
    for mon,c in a.items():
        for i,(name,u,d,ds) in enumerate(mon):
            key=(name,u,d)
            if key not in r:continue
            # parameter included: variation even and thus ordinary Leibniz sign
            if drop_h and any(x[0]=='T' for x in mon[:i]+mon[i+1:]):continue
            p=derivs(r[key],ds)
            for m,val in p.items():
                new,s=canon(mon[:i]+m+mon[i+1:])
                if s:
                    out[new]=out.get(new,0)+s*c*val
                    if not out[new]:del out[new]
    return out
def byparts(p,param):
    out={}
    for mon,c in p.items():
        ids=[i for i,v in enumerate(mon) if v[0] in param]
        assert len(ids)==1,(param,mon)
        i=ids[0]; name,u,d,ds=mon[i]
        other=mon[:i]+mon[i+1:]
        rest=derivs({other:F(1)},ds)
        var=(name,u,d,())
        for m,v in rest.items():
            new,s=canon((var,)+m)
            direct_sign=(-1)**sum(x[0] in ODD for x in mon[:i]) if name in ODD else 1
            if s:
                out[new]=out.get(new,0)+s*c*v*direct_sign*(-1)**len(ds)
                if not out[new]:del out[new]
    return out
def report(label,p,params=None):
    q=byparts(p,params) if params else p
    print(label, "raw",len(p),"reduced",len(q),flush=True)
    if q:
        print("FAIL first",list(q.items())[:3],flush=True)
    return not q
def main(data):
    global KIND
    tables,KIND=parse(data)
    acts={k:action(tables[k]) for k in ['VECTOR','CHIRAL','FIRST','SECOND','MASS','MASSBAR']}
    for k,a in acts.items():
        assert all(sum(v[0]=='T' for v in mon)<=1 and sum(v[0] in 'pqFGcCAlLD' for v in mon)==2 for mon in a)
        print('act',k,len(a),flush=True)
    rules={k:rule(tables[k]) for k in ['SOURCE','D_VECTOR','D_CHIRAL','D_MASS']}
    for k,r in rules.items():print('rule',k,sum(len(p) for p in r.values()),flush=True)
    S,DV,DC,DM=[rules[k] for k in ['SOURCE','D_VECTOR','D_CHIRAL','D_MASS']]
    for (name,u,d),p in S.items():
        if name=='T': assert p==S.get((name,u[::-1],d[::-1]),{}),('T symmetry',u,d)
    print('T symmetry PASS',flush=True)
    massless=combine(S,DV,DC)
    IV,Ichi,Ip,Ipp,M,Mbar=[acts[k] for k in ['VECTOR','CHIRAL','FIRST','SECOND','MASS','MASSBAR']]
    # Structural claim (c) checks donor table at h=0, prior to expanding curl.
    actual=set()
    for head,c in table_rows(tables['VECTOR']):
        word=splitword(head)
        if any(k=='T' for k,_ in word):continue
        if any(k in 'JKRfg' for k,_ in word):
            assert all(n==0 for _,n in word)
            actual.add(' '.join(k for k,_ in word))
    assert actual=={'J L a','K l b','R l L','J J L L','J K l L','K K l l'}
    print('vector source structure PASS',flush=True)
    res=[]
    res.append(report('S+delta I_chi',vary(Ichi,massless),set('eE')))
    res.append(report('S+delta M',vary(M,massless),set('eE')))
    res.append(report('S+delta Mbar',vary(Mbar,massless),set('eE')))
    res.append(report('S+delta I_V',vary(IV,massless),set('eE')))
    res.append(report('S+delta I_prime + delta_prime I_chiral',add(vary(Ip,massless),vary(Ichi,DM)),set('eE')))
    res.append(report('S+delta I_dblprime + delta_prime I_prime',add(vary(Ipp,massless),vary(Ip,DM)),set('eE')))
    res.append(report('delta_prime I_V',vary(IV,DM),set('eE')))
    res.append(report('delta_prime I_dblprime',vary(Ipp,DM),set('eE')))
    GA={('A',(i,),(j,)): { (('w',(),(),(2*i+j,)),):F(-1)} for i,j in product((0,1),repeat=2)}
    GP={('p',(),()):variable('w',(),()),('q',(),()):{ (('w',(),(),()),):F(-1)}}
    res.append(report('gauge vector',vary(IV,GA,False),set('w')))
    res.append(report('gauge mixed m',add(vary(Ip,GA,False),vary(Ichi,GP,False)),set('w')))
    res.append(report('gauge mixed m^2',add(vary(Ipp,GA,False),vary(Ip,GP,False)),set('w')))
    res.append(report('gauge m^3',vary(Ipp,GP,False),set('w')))
    # D_VECTOR(A=-dw)=0 individually. D_MASS(GA)+D_CHIRAL(GP)=0.
    for group,rr,gg in [('DV gauge',DV,GA),('DM+DC gauge',combine(DM,DC),combine(GA,GP))]:
        for key,p in rr.items():
            # linear matter rule; evaluate by replacing the unique matter variable
            # The transformation is matter-linear, so the first variation on a
            # gauge direction equals its value with matter replaced by that direction.
            assert all(sum(v[0] in 'pqFGcCAlLD' for v in mon)==1 for mon in p)
            res.append(report(group+' '+str(key),vary(p,gg,False)))
    print('RESULT',all(res),sum(res),len(res),flush=True)
    # Absolute-sign negative controls: vary the original exact terms, not an invariant rearrangement.
    mutant=action(tables['VECTOR'].replace('J L a|1:-1','J L a|1:1'))
    assert byparts(vary(mutant,massless),set('eE'))
    mutant=action(tables['FIRST'].replace('D p|0:-2','D p|0:2'))
    assert byparts(add(vary(mutant,massless),vary(Ichi,DM)),set('eE'))
    mutant=action(tables['CHIRAL'].replace('F G|0:-2','F G|0:2'))
    assert byparts(vary(mutant,massless),set('eE'))
    print('3 sign mutations detected',flush=True)
    assert all(res)

if __name__=='__main__': main(Path(sys.argv[1]).read_bytes())
