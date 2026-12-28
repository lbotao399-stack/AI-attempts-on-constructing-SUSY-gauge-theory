"""Cartesian checks of the scalar multiplication proof in Minimum.md.

Exact over Z for identities. Two finite fields independently test minors.
Coefficients of z^0 and z^1 give integer coordinates on homogeneous harmonics.
"""
from collections import defaultdict
from math import comb, factorial, isqrt

assert __debug__


def polynomials(n):
    return [(i,j,n-i-j) for i in range(n+1) for j in range(n+1-i)]


def move(a,i,t):
    w=list(a)
    w[i]+=t
    return tuple(w)


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def laplace(u,axes):
    w=defaultdict(int)
    for a,x in u.items():
        for i in axes:
            if a[i]>=2:
                w[move(a,i,-2)] += x*a[i]*(a[i]-1)
    return {a:v for a,v in w.items() if v}


def lift(a,p):
    value={(a[0],a[1],0):1}
    out={}
    k=a[2]
    while value:
        for u,z in value.items():
            out[move(u,2,k)] = z*factorial(p)//factorial(k)
        value={u:-z for u,z in laplace(value,range(2)).items()}
        k+=2
    assert not laplace(out,range(3))
    assert {x:v for x,v in out.items() if x[2]<=1}=={a:factorial(p)}
    return out


def turn(u,i):
    j,k=(i+1)%3,(i+2)%3
    out=defaultdict(int)
    for a,x in u.items():
        for b,c in ((j,k),(k,j)):
            if a[c]:
                out[move(move(a,b,1),c,-1)]+=a[c]*x*(1 if b==j else -1)
    return {x:v for x,v in out.items() if v}


def rank(columns,prime):
    basis={}
    for y in columns:
        x={i:z%prime for i,z in y.items() if z%prime}
        while x:
            a=max(x)
            if a not in basis:
                s=pow(x[a],-1,prime)
                basis[a]={i:v*s%prime for i,v in x.items()}
                break
            t=x[a]
            for i,v in basis[a].items():
                z=(x.get(i,0)-t*v)%prime
                if z:
                    x[i]=z
                else:
                    x.pop(i,None)
    return len(basis)


def rotations(p):
    hs={a:lift(a,p) for a in polynomials(p) if a[2]<2}
    assert len(hs)==2*p+1
    maps={}
    for a,v in hs.items():
        for i in range(3):
            w=turn(v,i)
            assert not laplace(w,range(3))
            coord={b:z for b,z in w.items() if b[2]<2}
            check=defaultdict(int)
            for b,z in coord.items():
                for m,x in hs[b].items():
                    check[m]+=x*z
            assert {x:z for x,z in check.items() if z}=={b:z*factorial(p) for b,z in w.items()}
            maps[a,i]=coord
    return hs,maps


def alternating(hs,F):
    cols=[]
    for a in hs:
        for i in range(3):
            col={}
            for j in range(3):
                if j==i:
                    continue
                k=3-i-j
                sign=1 if (j+1)%3==k else -1
                for b,z in F[a,j].items():
                    col[k,b]=z*sign
            cols.append(col)
    return cols


def relations(hs,F,n):
    # Multiplication and X dot J after clearing the common coordinate denominator.
    columns={(a,m):{plus(v,m):x for v,x in h.items()} for a,h in hs.items() for m in polynomials(n)}
    L=[]
    for a in hs:
        for m in polynomials(n-1):
            c={(b,move(m,i,1)):z for i in range(3) for b,z in F[a,i].items()}
            test=defaultdict(int)
            for k,z in c.items():
                for row,t in columns[k].items():
                    test[row]+=z*t
            assert not any(test.values())
            L.append(c)
    return columns,L


def main():
    primes=(1009,65521)
    assert all(all(q%d for d in range(2,isqrt(q)+1)) for q in primes)
    count=domain=0
    for p in range(1,9):
        hs,F=rotations(p)
        exchange=alternating(hs,F)
        for q in primes:
            assert rank(exchange,q)==3*(2*p+1)
        for n in range(p+3):
            C,L=relations(hs,F,n)
            r=sum(2*(p+n-2*i)+1 for i in range(min(n,(p+n)//2)+1))
            assert r==(2*p+1)*(n+1)+comb(max(0,n+1-p),2)
            assert len(C)==(2*p+1)*comb(n+2,2)
            for q in primes:
                assert rank(C.values(),q)==r
                assert rank(L,q)==len(C)-r
            count+=1
            domain+=len(C)
        print('spin',p,'exchange',len(exchange),'last coefficient degree',n,'image',r)
    print('primes',*primes,'exact sequences',count,'total middle dimension',domain)
    print('PASS')


if __name__=='__main__':
    main()
