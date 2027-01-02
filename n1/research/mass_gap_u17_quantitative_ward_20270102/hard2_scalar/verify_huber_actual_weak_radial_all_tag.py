import math,random
rng=random.Random(20270102)
def mul(p,q):
    a,b,c,d=p; e,f,g,h=q
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def exp(x,s):
    r=math.sqrt(sum(z*z for z in x)); m=math.sin(s*r)/r if r else s
    return (math.cos(s*r),*(m*z for z in x))
def chord(q):return math.sqrt((q[0]-1)**2+sum(a*a for a in q[1:]))
def face(xs,s):
    p=(1.,0.,0.,0.)
    for x in xs:p=mul(p,exp(x,s))
    return p
for _ in range(5000):
    xs=[[rng.uniform(-.01,.01) for _ in range(3)] for _ in range(4)]
    a=max(math.sqrt(sum(z*z for z in x)) for x in xs)
    t=max(chord(face(xs,1)),9*a*a)
    s=rng.random()
    d=chord(face(xs,s))
    assert d<=s*chord(face(xs,1))+8*s*(1-s)*a*a+1e-15
    assert d<t+1e-15
print('PASS 5000 actual SU2 four-link radial interpolation diagnostics; analytic bound independent of floating tests')
