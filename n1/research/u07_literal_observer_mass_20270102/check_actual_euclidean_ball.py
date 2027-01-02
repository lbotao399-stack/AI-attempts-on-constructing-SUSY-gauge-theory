#!/usr/bin/env python3
"""Exact integer original Euclidean B_{2R0} and positive faces.
This checks the explicit lift cube, not an l-infinity box substitute."""
from itertools import product,combinations

DIR=list(combinations(range(4),2))

def add(x,mu,s,n):
    return tuple((v+s*(j==mu))%n for j,v in enumerate(x))

def vertices(base,mu,nu,n):
    return (base,add(base,mu,1,n),add(base,nu,1,n),
            add(add(base,mu,1,n),nu,1,n))

def lifted_ball(n,R,x):
    r=2*R
    q=[d for d in product(range(-r,r+1),repeat=4) if sum(k*k for k in d)<=r*r]
    ys=[tuple((v+k)%n for v,k in zip(x,d)) for d in q]
    if 4*R+1<=n:
        assert len(set(ys))==len(q)
    return set(ys)

def cyclic_ball(n,R,x):
    r=2*R
    return {y for y in product(range(n),repeat=4)
            if sum(min(abs(v-w),n-abs(v-w))**2 for v,w in zip(x,y))<=r*r}

def faces_from_vertices(n,ball):
    fs=set()
    for y in ball:
        for mu,nu in DIR:
            bases=(y,add(y,mu,-1,n),add(y,nu,-1,n),
                   add(add(y,nu,-1,n),mu,-1,n))
            for b in bases: fs.add((b,mu,nu))
    assert len(fs)<=24*len(ball)
    return fs

def main():
    num=face_num=0
    for n,R in ((2,0),(3,0),(5,1),(6,1),(9,2),(10,2),(13,3),(14,3)):
        for x in ((0,0,0,0),(n-1,0,n-1,n//2)):
            B=lifted_ball(n,R,x);C=cyclic_ball(n,R,x)
            assert B==C
            assert len(B)<=(4*R+1)**4
            fs=faces_from_vertices(n,B)
            exact={(y,mu,nu) for y in product(range(n),repeat=4)
                   for mu,nu in DIR if any(z in B for z in vertices(y,mu,nu,n))}
            assert fs==exact
            assert len(fs)<=24*(4*R+1)**4
            num+=1;face_num+=len(fs)
            if R>0:
                # Corner of the l-infinity box is outside the Euclidean ball.
                corner=tuple((a+2*R)%n for a in x)
                assert corner not in B
    print(f"PASS {num} exact injective Euclidean periodic lift balls including seam centers")
    print(f"PASS {face_num} actual positive face records, complete four-vertex incidence and 24(4R+1)^4 bound")
    print("PASS l-infinity box is strictly larger for nonzero radius (not identical roster)")
    print("Scope: exact finite integer diagnostic; no analytic probability estimate or Lean credit.")
if __name__=="__main__":
    main()
