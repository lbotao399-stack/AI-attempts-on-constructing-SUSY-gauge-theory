#!/usr/bin/env python3
"""Exact one-axis Wilson tree and compact reference quartic controls."""
from fractions import Fraction as F
from itertools import product
import json


def solve(a, b):
    n = len(b)
    z = [[F(t) for t in row] + [F(v)] for row, v in zip(a, b)]
    for k in range(n):
        pivot = next(i for i in range(k, n) if z[i][k])
        z[k], z[pivot] = z[pivot], z[k]
        d = z[k][k]
        z[k] = [x/d for x in z[k]]
        for i in range(n):
            if i != k and z[i][k]:
                d = z[i][k]
                z[i] = [x-d*y for x, y in zip(z[i], z[k])]
    return [r[-1] for r in z]


def inner(a, b):
    return sum(x*y for x, y in zip(a, b))


def moments(z):
    return [sum(v**k for v in z)/len(z) for k in range(1, 4)]


def kernel4(z):
    a, b, c = moments(z)
    return -a*c/24+a*a*b/16-a**4/32


def p4(p, w):
    return (-44177*(p**4+w**4)+158024*(p**3*w+p*w**3)-228180*p*p*w*w)/3779136


def complete_geometry(y, f, expected_q, expected_4):
    """Evaluate all original plaquettes and all 81 paths in the actual forest."""
    m = len(y); sizes = (3, 3*m, 3, 3)
    sites = list(product(*(range(s) for s in sizes)))
    roots = [(0, 3*i, 0, 0) for i in range(m)]
    offsets = list(product(range(3), repeat=4))
    blockmean = [sum(f[3*i:3*i+3])/3 for i in range(m)]
    def shift(x, mu, n=1):
        return tuple((v+(n if i == mu else 0))%sizes[i] for i, v in enumerate(x))
    def frame0(x):
        return -blockmean[x[1]//3]
    def initial(x, mu):
        return (f[x[1]] if mu == 2 else F(0))+frame0(x)-frame0(shift(x,mu))
    def connector(root, r, link):
        pos=root; out=F(0)
        for mu, count in enumerate(r):
            for _ in range(count):
                out+=link(pos,mu); pos=shift(pos,mu)
        return pos,out
    forestframe={}
    forest=set()
    for root in roots:
        for r in offsets:
            pos=root
            for mu,count in enumerate(r):
                for _ in range(count):
                    forest.add((pos,mu)); pos=shift(pos,mu)
            pos,u=connector(root,r,initial)
            forestframe[pos]=u
    assert len(forest)==80*m and len(forestframe)==81*m
    def link(x,mu):
        return initial(x,mu)+forestframe[x]-forestframe[shift(x,mu)]
    assert all(link(x,mu)==0 for x,mu in forest)
    q=F(0); fourth=F(0); planes=0; paths=0
    for x in sites:
        for mu in range(4):
            for nu in range(mu+1,4):
                d=link(x,mu)+link(shift(x,mu),nu)-link(shift(x,nu),mu)-link(x,nu)
                q+=d*d/2; fourth-=d**4/96; planes+=1
    for i,root in enumerate(roots):
        for mu in range(4):
            target=shift(root,mu,3)
            residuals=[]
            for r in offsets:
                pos,a=connector(root,r,link)
                for _ in range(3):
                    a+=link(pos,mu); pos=shift(pos,mu)
                end,b=connector(target,r,link)
                assert pos==end
                residuals.append(a-b-(y[i] if mu==2 else 0)); paths+=1
            q+=moments(residuals)[0]**2/2
            fourth+=kernel4(residuals)
    assert q==expected_q and fourth==expected_4
    return paths,planes


def response(y, eigenwave):
    m=len(y); n=3*m
    A=[[F(0) for j in range(n)] for i in range(n)]
    for i in range(n):
        A[i][i]+=54
        A[i][(i+1)%n]-=27
        A[i][(i-1)%n]-=27
        for j in range(3*(i//3),3*(i//3)+3):
            A[i][j]+=1
    rhs=[y[i//3] for i in range(n)]
    f=solve(A,rhs)
    assert [inner(row,f) for row in A]==rhs
    df=[f[(i+1)%n]-f[i] for i in range(n)]
    dy=[y[(i+1)%m]-y[i] for i in range(m)]
    Kmat=[[F(0) for j in range(m)] for i in range(m)]
    for i in range(m):
        Kmat[i][i]+=73
        Kmat[i][(i-1)%m]-=23
        Kmat[i][(i+1)%m]-=23
    w=solve(Kmat,[27*x for x in dy])
    residuals=[[3*f[j]-y[i] for j in range(3*i,3*i+3)] for i in range(m)]
    for i in range(m):
        p,v=w[(i-1)%m],w[i]
        assert df[3*i:3*i+3]==[(2*p+v)/27,(p+2*v)/27,v/9]
        assert residuals[i]==[(23*v-32*p)/27,26*(v-p)/27,(32*v-23*p)/27]
    quad=(27*sum(x*x for x in df)+sum(moments(z)[0]**2 for z in residuals))/2
    quartic=-F(27,96)*sum(x**4 for x in df)+sum(kernel4(z) for z in residuals)
    assert quad==inner(dy,w)/2
    assert quartic==sum(p4(w[(i-1)%m],w[i]) for i in range(m))
    path_count,plaquette_count=complete_geometry(y,f,quad,quartic)
    result={'cells':m,'quadratic':str(quad),'actual_quartic':str(quartic),
            'path_products_checked':path_count,'plaquettes_checked':plaquette_count}
    if eigenwave:
        d2=sum(x*x for x in dy); d4=sum(x**4 for x in dy)
        K=inner(dy,w)/d2
        assert all(t==K*x for t,x in zip(w,dy))
        h=d2/sum(x*x for x in y)
        assert K==1/(1+F(23,27)*h)
        ref=(F(1,32)-K/24)*d4
        result.update({'K':str(K),'reference_quartic':str(ref),
                       'required_local_quartic_correction':str((quartic-ref)/d4)})
    return result


def depth_poly(p, w, j):
    n=3**j; d=w-p
    fine=-( (p**4+p**3*w+p*p*w*w+p*w**3+w**4)/5
           +d*(w**3-p**3)/F(3*n*n)-d**4/F(30*n**4))/F(96*n**4)
    trans=-d*d*(3024*(p*p+p*w+w*w)*sum(F(1,729**s) for s in range(j))
                 +19007*d*d*sum(F(1,6561**s) for s in range(j)))/1889568
    return fine+trans


def full_history(y,j):
    """Independent exact simultaneous quadratic solve; do not use the lift formula."""
    m=len(y); counts=[m*3**(j-i) for i in range(j+1)]
    offsets=[sum(counts[:i]) for i in range(j)]
    n=sum(counts[:j]); A=[[F(0) for _ in range(n)] for _ in range(n)]; rhs=[F(0)]*n
    def addrow(row,scale,target=F(0)):
        for a,x in row.items():
            rhs[a]+=scale*x*target
            for b,v in row.items(): A[a][b]+=scale*x*v
    for x in range(counts[0]):
        addrow({x:F(-1),(x+1)%counts[0]:F(1)},27**j)
    for i in range(1,j+1):
        for x in range(counts[i]):
            row={offsets[i-1]+3*x+r:F(1) for r in range(3)}
            if i==j: addrow(row,1,y[x])
            else:
                row[offsets[i]+x]=F(-1)
                addrow(row,27**(j-i))
    sol=solve(A,rhs)
    assert all(inner(row,sol)==v for row,v in zip(A,rhs))
    history=[sol[offsets[i]:offsets[i]+counts[i]] for i in range(j)]+[y]
    diffs=[[u[(x+1)%len(u)]-u[x] for x in range(len(u))] for u in history]
    filtered=[]
    for i,d in enumerate(diffs):
        a=F(23,24)*(1-F(1,9**i)); l=len(d)
        H=[[F(0) for _ in range(l)] for _ in range(l)]
        for k in range(l):
            H[k][k]+=1+2*a; H[k][(k-1)%l]-=a; H[k][(k+1)%l]-=a
        filtered.append(solve(H,d))
    q=F(27**j,2)*sum(v*v for v in diffs[0]); Q=-F(27**j,96)*sum(v**4 for v in diffs[0])
    for i in range(1,j+1):
        for x in range(counts[i]):
            z=[3*history[i-1][3*x+r]-history[i][x] for r in range(3)]
            q+=F(27**(j-i),2)*moments(z)[0]**2
            Q+=27**(j-i)*kernel4(z)
            p,w=filtered[i][(x-1)%counts[i]],filtered[i][x]
            assert z==[(23*w-32*p)/27,26*(w-p)/27,(32*w-23*p)/27]
            assert filtered[i-1][3*x:3*x+3]==[(2*p+w)/27,(p+2*w)/27,w/9]
    assert q==inner(diffs[-1],filtered[-1])/2
    w=filtered[-1]
    assert Q==sum(depth_poly(w[(x-1)%m],w[x],j) for x in range(m))
    for i in range(j+1):
        nscale=3**(j-i)
        for x in range(m):
            p,v=w[(x-1)%m],w[x]
            assert filtered[i][nscale*x:nscale*(x+1)]==[(p+F(r+1,nscale)*(v-p))/nscale**2 for r in range(nscale)]
    assert depth_poly(F(1),F(1),j)==-F(1,96*81**j)
    return {'depth':j,'terminal_cells':m,'scalar_history_coordinates':n,'quadratic':str(q),'quartic':str(Q)}


def main():
    profiles=[[F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2)],
              [F((-1)**i) for i in range(6)],
              [F(1),F(-1,2),F(-1,2),F(1),F(-1,2),F(-1,2)],
              [F(2),F(-3,2),F(1,7),F(3),F(0)],
              [F(1),F(-1)]]
    results=[response(y,i<3) for i,y in enumerate(profiles)]
    coefficients=[F(r['required_local_quartic_correction']) for r in results[:3]]
    assert coefficients==[F(-194989,20000000),F(-4459838,200533921),F(-337693,16777216)]
    assert p4(F(1),F(1))==F(-1,7776)
    const_correction=p4(F(1),F(1))+F(1,24)-F(1,32)
    assert const_correction==F(5,486)
    absolute_coefficients=2*(F(2*44177+2*158024+228180,3779136)+F(1,24)+F(1,32))+const_correction
    assert absolute_coefficients==F(28987,59049)<1
    for a,b in product((F(-2),F(1,3),F(0)),repeat=2):
        assert depth_poly(a,b,1)==p4(a,b)
    histories=[full_history([F(1),F(-1)],j) for j in range(1,5)]
    histories.append(full_history([F(2),F(-1,3),F(1,7)],3))
    return {'depth_history_controls':histories,'profiles':results,'total_path_products':sum(r['path_products_checked'] for r in results),
            'total_plaquettes':sum(r['plaquettes_checked'] for r in results),
            'constant_flux_correction':str(const_correction),
            'covariant_quartic_absolute_coefficient_sum':str(absolute_coefficients)}


if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))

