import itertools,mpmath as m
m.mp.dps=45
N=8
def APcalc(q):
    p,q1,q2,q3=q
    a=sum(1-m.cos(x) for x in q[1:])-1
    b=sum(m.sin(x)**2 for x in q[1:])
    # Evaluate second derivative independently by mpmath's arbitrary-precision differentiation.
    def f(t):
        W=a+1-m.cos(t);R=m.sqrt(W*W+b+m.sin(t)**2)
        return m.log((R+W)/(2*R))
    return m.diff(f,p,2)
def Pcalc(q):
    p=q[0];a=sum(2*(1-m.cos(x)) for x in q[1:])
    return m.diff(lambda t:m.log(a+2*(1-m.cos(t))),p,2)
A=[2*m.pi*(i+m.mpf('.5'))/N for i in range(N)]
P=[2*m.pi*i/N for i in range(N)]
fa=m.fsum(APcalc(q) for q in itertools.product(A,repeat=4))
fb=m.fsum(Pcalc(q) for j,q in enumerate(itertools.product(P,repeat=4)) if j)
print('F',m.nstr(fa,40));print('B',m.nstr(fb,40));print('Delta',m.nstr(fa-fb,40));assert m.mpf('.43')<fa-fb<m.mpf('.44')
