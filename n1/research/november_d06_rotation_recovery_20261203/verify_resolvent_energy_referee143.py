"""Independent exact review fixtures, not a discretization proof for the Wilson law."""
from fractions import Fraction as Q
from hashlib import sha1
from pathlib import Path
from itertools import product

scope = Path("n1/research/november_d06_rotation_recovery_20261203")
here = Path(__file__).resolve().parent
roots = [here, here.parent/"r142_leads/replay_repo"/scope]
pins = {
    "good_domain141.md":"bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0",
    "good_review141.md":"6d73c0da2e392b5015241bb78a0f1bc83ab5fb9d",
    "clock_moments142.md":"a2a17e0e83922af8f7c2f4384b3c893bfd508152",
    "clock_moments_referee142.md":"7149ebee4b75894ef926acb9355ea66a0fd1002e",
    "shell138.md":"6bf754a651082b9ff57b44d850b4f1259549b767",
    "hodge141.md":"eea11f616385cf6e5717621754a39960232c3547",
    "hodge_static142.md":"8c3c379bef44cd5e3f5e801d45583a260f5b7e80",
    "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
    "collective134.md":"97ad7d945335f44be0571344c4142ff9559f9e96",
}
for n,h in pins.items():
    b=next((p/n).read_bytes() for p in roots if (p/n).is_file())
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==h,n

def solve(a,b):
    n=len(b)
    s=[[Q(t) for t in row]+[Q(v)] for row,v in zip(a,b)]
    for i in range(n):
        j=next(j for j in range(i,n) if s[j][i])
        s[i],s[j]=s[j],s[i]
        piv=s[i][i]
        s[i]=[t/piv for t in s[i]]
        for j in range(n):
            if j!=i:
                t=s[j][i]
                s[j]=[a-t*b for a,b in zip(s[j],s[i])]
    return [r[-1] for r in s]

# Weighted affine cells on five vertices, using trapezoidal mass per cell:
# boundary masses split by cell, so the exterior includes its own trace energy.
allc=(0,1,2,3); inc=(1,2); exc=(0,3)
verts=tuple(range(5)); z=[Q(0)]*5
bs=[[Q(i==j) for i in verts] for j in verts]
def sub(x,y):return [a-b for a,b in zip(x,y)]
def dot(c,m,x,y):
    return sum(m[i]*(x[i]*y[i]+x[i+1]*y[i+1])/2 for i in c)
def stiffness(c,k,x,y):
    return sum(k[i]*(x[i+1]-x[i])*(y[i+1]-y[i]) for i in c)
def norm(c,k,m,x,y,l):return stiffness(c,k,x,y)+l*dot(c,m,x,y)
def sol(c,k,m,vs,g,l):
    v=z[:]
    soln=solve([[norm(c,k,m,bs[i],bs[j],l) for j in vs] for i in vs],
               [l*dot(c,m,g,bs[i]) for i in vs])
    for i,b in zip(vs,soln):v[i]=b
    return v
n=0
for kk,mm,l,gg in product([(2,1,4,9),(9,4,1,2)],[(1,2,3,1),(1,1,1,1)],
                    map(Q,["1/9","1/3","1","7","47"]),
                    [(7,1,-3,5,0),(0,1,0,0,-2),(3,3,3,3,3),(0,0,1,0,0)]):
    k=tuple(map(Q,kk));m=tuple(map(Q,mm));g=tuple(map(Q,gg)); l=Q(l)
    f=sol(allc,k,m,verts,g,l);r=sol(inc,k,m,(1,2,3),g,l);d=sol(inc,k,m,(2,),g,l)
    en=lambda c,x:norm(c,k,m,x,x,l)
    df,dr,fr=sub(f,d),sub(r,d),sub(f,r)
    a=l*(dot(allc,m,g,f)-dot(inc,m,g,d)); b=l*dot(inc,m,g,dr)
    assert norm(inc,k,m,df,bs[2],l)==norm(inc,k,m,dr,bs[2],l)==0
    assert a==en(exc,f)+en(inc,df)>=0
    assert b==en(inc,dr)>=0
    assert en(exc,f)+en(inc,fr)<=2*(a+b)
    # The zero extension is of the scalar/gradient L² fields separately,
    # so the exterior derivative comparison is the exterior energy of f.
    assert stiffness(exc,k,f,f)+stiffness(inc,k,fr,fr)<=2*(a+b)
    assert l*(dot(exc,m,f,f)+dot(inc,m,fr,fr))<=2*(a+b)
    n+=1

# p-even complex accretivity, no approximate argument branch calculations.
ct=0
for p,x,y in product((2,4,6,8,16),range(-7,8),range(-7,8)):
    # x=d rho, y=rho*d phi, divide out common rho^(p-2).
    re=(p-1)*x*x+y*y; im=(p-2)*x*y
    assert 4*(p-1)*im**2<=(p-2)**2*re**2
    # expanded (x+iy)*((p-1)x-iy): PLUS (p-2)xy for u in first slot.
    assert im==y*(p-1)*x-x*y
    ct+=1
assert Q((8-2)**2,4*(8-1))==Q(9,7)<3 # phi<pi/3, choosing theta=2pi/3
assert -20*(Q(1,2)-Q(1,8))==Q(-15,2)
# Exponents in N for a=N^-u to within constants
for u in (Q(1),Q(1,2)):
    assert -20+2*u==-18 if u==1 else -20+2*u==-19
    assert Q(3,2)*Q(4,3)*u==2*u
    assert Q(-15,2)+Q(3,2)*Q(4,3)*u+2*u<0
print(f"{len(pins)} original Wilson blobs; {n} rational weighted-form solves/triples; "
      f"{ct} exact complex-sector identities; real/complex clocks & prices passed")

# Independent small/large h exponents (norm prices of original and perturbed
# response factors); every term of the four quadratic error pairings.
a0,a1=Q(3,2),Q(1)
dwi=a0+1; dy=max(a0,dwi)
assert dy==dwi==Q(5,2)
jvc=a1+dy+1; jvs=2*dy+1
jcc=a1+dwi; jcs=2*dwi
assert (jvc,jvs,jcc,jcs)==(Q(9,2),Q(6),Q(7,2),Q(5))
a_powers=tuple(Q(4,3)*j-2 for j in (jvc,jvs,jcc,jcs))
assert a_powers==(Q(4),Q(6),Q(8,3),Q(14,3))
for u,expected in ((Q(1),(Q(-7,2),Q(-9))), (Q(1,2),(Q(-11,2),Q(-12)))):
    prices=tuple(-base+u*power for base,power in zip(
        (Q(15,2),Q(15),Q(15,2),Q(15)),a_powers))
    assert prices[:2]==expected and prices[0]>prices[2] and prices[1]>prices[3]
# Inverse h powers in large sector:
dwi_hi=Q(1,2)+1; dy_hi=min(Q(1,2),dwi_hi)
assert (Q(1,2)+dy_hi+1,2*dy_hi+1,1+dwi_hi,2*dwi_hi)==(Q(2),Q(2),Q(5,2),Q(3))

# Exact Gaussian rationals via (real,imag) pairs. Distinct left/right z
# frequency test, on a noncommuting positive H and nontrivial vertices.
def C(x): return (Q(x),Q(0))
def conj(z): return z[0],-z[1]
def add(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[0],-x[1]
def mul(x,y): return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def csub(x,y):return add(x,neg(y))
def inv(x):
    d=x[0]**2+x[1]**2
    return x[0]/d,-x[1]/d
def vadd(x,y):return tuple(add(a,b) for a,b in zip(x,y))
def vsub(x,y):return tuple(csub(a,b) for a,b in zip(x,y))
def mv(M,x):return tuple(add(mul(a,x[0]),mul(b,x[1])) for a,b in M)
def pair(x,y):return add(mul(conj(x[0]),y[0]),mul(conj(x[1]),y[1]))
def realmat(a,b,c,d):return ((C(a),C(b)),(C(c),C(d)))
def imat(H,z):
    a,b=H[0];c,d=H[1];a=add(a,z);d=add(d,z)
    e=inv(csub(mul(a,d),mul(b,c)))
    return ((mul(d,e),mul(neg(b),e)),(mul(neg(c),e),mul(a,e)))
H=realmat(2,1,1,3); J=realmat(1,-1,-1,0); K=realmat(0,2,2,1)
v=(C(1),C(-2)); dv=(C(-1),C(3))
nsub=0
for z,pert in product([(Q(1,2),Q(3,4)),(Q(-1,5),Q(1,2)),(Q(2),Q(-1,3))],
                       [(C(1),C(0)),((Q(0),Q(2)),C(-2)),(C(-1),(Q(1),Q(-2)))]):
    g,gl=imat(H,z),imat(H,conj(z))
    w,wl=mv(g,v),mv(gl,v)
    u,ul=mv(g,vsub(dv,mv(J,w))),mv(gl,vsub(dv,mv(J,wl)))
    y,yl=vadd(mv(K,w),mv(J,u)),vadd(mv(K,wl),mv(J,ul))
    dW,dWL=pert,tuple(map(conj,pert))
    up,ulp=mv(g,vsub(dv,mv(J,vadd(w,dW)))),mv(gl,vsub(dv,mv(J,vadd(wl,dWL))))
    dU,dUL=mv(g,mv(J,tuple(map(neg,dW)))),mv(gl,mv(J,tuple(map(neg,dWL))))
    assert up==vadd(u,dU) and ulp==vadd(ul,dUL)
    yp,ylp=vadd(mv(K,vadd(w,dW)),mv(J,up)),vadd(mv(K,vadd(wl,dWL)),mv(J,ulp))
    dY,dYL=vadd(mv(K,dW),mv(J,dU)),vadd(mv(K,dWL),mv(J,dUL))
    assert yp==vadd(y,dY) and ylp==vadd(yl,dYL)
    orig=csub(pair(yl,mv(g,y)),pair(ul,mv(K,u)))
    subst=csub(pair(ylp,mv(g,yp)),pair(ulp,mv(K,up)))
    Vdiff=add(add(pair(dYL,mv(g,y)),pair(yl,mv(g,dY))),pair(dYL,mv(g,dY)))
    Cdiff=add(add(pair(dUL,mv(K,u)),pair(ul,mv(K,dU))),pair(dUL,mv(K,dU)))
    assert csub(subst,orig)==csub(Vdiff,Cdiff)
    nsub+=1
print(f"{nsub} exact noncommuting complex substitutions; four shear error contour powers "
      "and both selected calendars passed")
