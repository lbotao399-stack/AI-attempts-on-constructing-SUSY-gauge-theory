"""Exhaustive small ternary cell and private-line tests for the measured maps."""
from itertools import product
from fractions import Fraction as F


def route(site,b,mode):
    start=[0]*4
    runs=[]
    def move(i,amount,h):
        if amount:
            runs.append((tuple(start),i,amount,h))
            start[i]+=amount
    while b>1:
        h=b//3
        if mode==0:
            for i in range(4):
                move(i,h,h)
        for i in ((1,2,3,0) if mode==2 else range(4)):
            move(i,((site[i]//h)%3-(mode==0))*h,h)
        b=h
    assert tuple(start)==site
    return runs


def use(run,point):
    base,i,amount,h=run
    return (i==0 and base[1:]==point[1:]
            and min(base[0],base[0]+amount)<=point[0]<max(base[0],base[0]+amount))


def digits():
    tested=0
    for site in product(range(9),repeat=4):
        paths=[route(site,9,m) for m in range(3)]
        for h in (1,3):
            digit=[v//h%3 for v in site]
            origin=[v//(3*h)*(3*h) for v in site]
            if digit==[2]*4:
                p=tuple(v+h for v in origin)
                assert [sum(use(r,p) for r in path) for path in paths]==[1,0,0]
                tested+=1
            if min(digit[:2])>0:
                p=tuple(origin)
                assert [sum(use(r,p) for r in path) for path in paths[1:]]==[1,0]
                tested+=1
    return tested


def layers():
    for n in (3,9,27,81,243,729):
        for x in range(n):
            vals=[0]+[r[0][0]+r[2] for r in route((x,0,0,0),n,0) if r[1]==0]
            assert n-x<=3*(n-max(vals))
        for i,j in ((0,1),(0,2),(1,2)):
            for mode in range(3):
                c=n if (mode==0 and i==0) else j*n
                for l in range(1,n//3+1):
                    hits=[int(min(h,n*i0)<=c-l<max(h,n*i0))
                          for i0 in (i,j) for h in [n if mode==0 else 0]]
                    assert sum(hits)==1
    assert F(56,25)/2>1
    assert F(199,100)-(1+F(19,25))==F(23,100)
    assert 8-4>1+F(19,25)


if __name__=='__main__':
    layers()
    print(digits(),'successful digit cases, sibling cuts and logarithmic powers passed.')

