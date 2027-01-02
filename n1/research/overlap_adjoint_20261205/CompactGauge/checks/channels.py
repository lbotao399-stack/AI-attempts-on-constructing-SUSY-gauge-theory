"""Finite signed-permutation spin intertwiners, including central, mixed and order-two sectors."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import ident, kron, mul, scale, tr, parity

axes=tuple(range(4))
planes=tuple(combinations(axes,2))
jets=list(product(axes,planes))
spin=[1,1,-1,-1]
eps=[[0,1],[-1,0]]
sig=[[[0,1],[1,0]],scale(eps,-1j),[[1,0],[0,-1]]]
gamma=[kron(sig[1],s) for s in sig]+[kron(sig[0],ident(2))]
chir=kron(sig[2],ident(2))
c=scale(kron(ident(2),eps),-1)
c=mul(c,chir)


def rank(columns):
    base={}
    for col in columns:
        v=list(map(Q,col))
        for j in sorted(base):
            if v[j]:
                v=[a-v[j]*b for a,b in zip(v,base[j])]
        j=next((i for i,x in enumerate(v) if x),None)
        if j is not None:
            base[j]=[a/v[j] for a in v]
    return len(base)


def blade(labels):
    return mul(ident(4),*(gamma[i] for i in labels))


def orbit(objects,perm):
    result={}
    for item in objects:
        key=min(perm(item))
        result.setdefault(key,[]).append(item)
    return list(result.values())


def tensor(labels,sgn):
    g=blade(labels)
    u=mul(c,g)
    assert tr(u)==scale(u,sgn)
    triples=(combinations_with_replacement if sgn==1 else combinations)(axes,3)
    signs=[]
    vec=[]
    for (i,j,k),l in product(triples,axes):
        v=u[i][j]*g[l][k]+sgn*u[i][k]*g[l][j]+u[j][k]*g[l][i]
        assert v.imag==0 and int(v.real)==v.real
        vec.append(int(v.real))
        signs.append(spin[i]+spin[j]+spin[k]+spin[l])
    return vec,signs


def permute(p,ix):
    return tuple(sorted(p[i] for i in ix))


def ranks(shape):
    group=[p for p in permutations(axes) if tuple(shape[i] for i in p)==shape]
    act=lambda ix:[permute(p,ix) for p in group]
    nplane=len(orbit(planes,act))
    njet=len(orbit(jets,lambda j:[(p[j[0]],permute(p,j[1])) for p in group]))
    dims=[]
    vectors={}
    for sign,lengths in [(1,(1,2)),(-1,(0,3,4))]:
        columns=[]
        for elems in orbit([v for n in lengths for v in combinations(axes,n)],act):
            vecs=[]
            for v in elems:
                vec,charges=tensor(v,sign)
                if len(v)==1:
                    vectors[v[0]]=vec
                vecs.append(vec)
            columns.append(list(map(sum,zip(*vecs))))
        n=rank(columns)
        dims.append(n)
        for order in (2,4,6,8,10):
            reduced=rank([[x for x,a in zip(col,charges) if a%order] for col in columns])
            if order in (2,4):
                assert not reduced
            if order==6:
                dims.append(n-reduced)
            if order>6:
                assert dims[-1]==n-reduced
    relations=[]
    def relation(terms,axis=None):
        col=[0]*(len(jets)+80)
        for p in group:
            for j,pair,coef in terms:
                col[jets.index((p[j],permute(p,pair)))]+=coef
            if axis is not None:
                for i,x in enumerate(vectors[p[axis]]):
                    col[len(jets)+i]-=x
        relations.append(col)
    for triple in combinations(axes,3):
        relation([(i,set(triple)-{i},1) for i in triple])
    for pair in planes:
        relation([(j,pair,1-2*(j in pair)) for j in axes])
    for k in axes:
        relation([(j,(j,k),1) for j in axes if j!=k],k)
    return (nplane,njet,*dims,rank(relations))


def central(shape):
    group=[p for p in permutations(axes) if tuple(shape[i] for i in p)==shape]
    derivatives=[]
    for degree in range(4):
        entries=list(combinations_with_replacement(axes,degree))
        cols=[]
        for indices in entries:
            v=[0]*len(entries)
            for p in group:
                image=[p[i] for i in indices]
                v[entries.index(tuple(sorted(image)))]+=parity(image)
            cols.append(v)
        derivatives.append(rank(cols))
    # The identical simple fields occupy i and j. The central field is k.
    mixed=[]
    action=lambda x:[permute(p,x) for p in group]
    for elems in orbit([v for l in (0,3,4) for v in combinations(axes,l)],action):
        gs=[(mul(c,blade(e)),blade(e)) for e in elems]
        col=[]
        signs=[]
        for i,j,k,u in product(axes,repeat=4):
            val=sum(b[i][j]*g[u][k] for b,g in gs)
            assert not val.imag and int(val.real)==val.real
            col.append(int(val.real))
            signs.append((spin[i]+spin[j],spin[k]+spin[u]))
        mixed.append(col)
    # The independent central circle forbids a nonzero second charge.
    for order in (2,4,6,8):
        reduced=rank([[x for x,(a,b) in zip(col,signs) if a%order or b] for col in mixed])
        assert reduced==2
    return tuple(derivatives),rank(mixed),rank(mixed)-reduced


def check():
    blades=[blade(v) for n in range(5) for v in combinations(axes,n)]
    assert mul(*gamma)==chir
    for x,y in product(blades,repeat=2):
        gram=sum(u.conjugate()*v for r,s in zip(x,y) for u,v in zip(r,s))
        assert gram==4*int(x==y)
    assert sum(tr(mul(c,v))==scale(mul(c,v),-1) for v in blades)==6
    for g in gamma:
        lift=scale(mul(chir,g),1j)
        assert mul(tr(lift),c,lift)==c
        assert mul(lift,lift)==ident(4)
        for h in gamma:
            assert mul(lift,h,lift)==scale(h,-1 if h==g else 1)
    for shape,expected in [('1234',(6,24,5,3,1,1,13)),('1123',(4,14,3,2,1,1,9)),
                           ('1122',(3,8,2,1,1,1,6)),('1112',(2,6,1,1,1,1,5)),
                           ('1111',(1,2,0,0,1,1,2))]:
        actual=ranks(tuple(shape))
        assert actual==expected
        print(shape,actual)
    for shape,quotient,rel,dc,pre,post in [
        ('1234',16,6,(1,4,10,20),6,4),
        ('1123',8,4,(1,3,6,11),5,3),
        ('1122',4,3,(1,2,3,6),4,2),
        ('1112',2,2,(1,2,3,5),4,2),
        ('1111',0,1,(1,1,1,2),3,1)]:
        pp,jets1,bracket,_,_,_,relations=ranks(tuple(shape))
        assert (jets1+bracket-relations,pp)==(quotient,rel)
        assert central(tuple(shape))==(dc,pre,post)
        print(shape,'order two',quotient,rel,'central jets',dc,'mixed',pre,post)


if __name__=='__main__':
    check()
