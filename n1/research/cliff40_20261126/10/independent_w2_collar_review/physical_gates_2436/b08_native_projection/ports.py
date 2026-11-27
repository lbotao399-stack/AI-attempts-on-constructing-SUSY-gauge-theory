"""Outward arithmetic is caller-supplied. These are exact algebraic source ports."""
def matv(m,v):
    return tuple(sum(mij*vj for mij,vj in zip(row,v)) for row in m)
def proj(a,b,C,gamma0,u1,u2):
    if len(a)!=4 or len(b)!=4 or len(C)!=4 or len(gamma0)!=4 or any(len(x)!=4 for x in (*C,*gamma0)):
        raise ValueError("four-component original spin basis required")
    w=matv(C,tuple(u1*x-u2*y for x,y in zip(a,matv(gamma0,a))))
    return sum(x*y for x,y in zip(b,w)),sum(abs(x)**2 for x in w),sum(abs(x)**2 for x in b)
def mark_row(r,s,a_mag,b_mag,b_ele,C,gamma0,u1,u2,Z,Vs=1,bnear=2):
    if r<=0 or s<=0 or Z<=0 or Vs<=0 or bnear<1:
        raise ValueError("positive AP physical denominator and spectrum required")
    y1,y0=s**11*r**21,s**9*r**23
    w=(y1+y0)/(2*Vs*Z); q=(s*s-r*r)/(s*s+r*r)
    if len(b_mag)!=4 or len(b_ele)!=4:
        raise ValueError("both original full-probe components required")
    b=tuple(x+y for x,y in zip(b_mag,b_ele))
    k,na,nb=proj(a_mag,b,C,gamma0,u1,u2)
    return dict(near=max(r,s)<=bnear*min(r,s),signed=w*q*k,A=w*abs(q)*na,B=w*abs(q)*nb)
