from fractions import Fraction as F

def d(x,h):
    return [(a-b)/(2*h) for a,b in zip([-x[-1],*x[:-1]],x)]

def inv(y,h):
    total=sum(y); left=0; out=[]
    for v in y:
        left+=v
        out.append(h*(total-2*left))
    return out

def block(x,l):
    return [sum(x[i:i+l])/l for i in range(0,len(x),l)]

def lift(y,l):
    return [a+(b-a)*j/l for a,b in zip(y,[*y[1:],-y[0]]) for j in range(l)]

def pair(x,y,a):
    return a*sum(t*u for t,u in zip(x,y))

ncase=0
for n in (1,2,4,9):
    h=F(2,n)
    for l in (2,3,5):
        a=h/l
        m0=[F((k*k+2*k)%7-2,11) for k in range(n*l)]
        m1=[F((k*k+3*k)%5-1,13) for k in range(n)]
        eta=[F((k*53)%13-4,9) for k in range(n)]
        r0=d(block(m0,l),h)
        assert pair(lift(eta,l),d(m0,a),a)==pair(eta,r0,h)
        r1=d(m1,h)
        for z0,z1 in ((F(3,7),F(2,9)),(F(-1,5),F(10,3)),(F(2,11),F(2,11))):
            raw=[z0*u-z1*v for u,v in zip(r1,r0)]
            restored=[u/(z0*z1) for u in inv(raw,h)]
            assert restored==[u/z1-v/z0 for u,v in zip(m1,block(m0,l))]
            assert d(inv(raw,h),h)==raw
            assert h*sum(map(abs,inv(raw,h)))<=n*h*h*sum(map(abs,raw))
            ncase+=1
assert ncase==36
print('36 exact AP sparse/odd/even-block, signed-normalizer and half-prefix checks passed')
print('scope: identity and conditioning norm; no original adjacent interacting supplier')
