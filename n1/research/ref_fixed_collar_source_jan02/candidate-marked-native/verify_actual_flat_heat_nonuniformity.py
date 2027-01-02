# Independent direct literal 4x4 matrix checks. Diagnostic, not a proof
# of interacting gauge integrated estimates.
import itertools
import mpmath as m
m.mp.dps=250
I=m.j
G=[m.matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
   m.matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   m.matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
   m.matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
Z=m.eye(4)
Gamma=m.diag([1,1,-1,-1])
C=m.matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
Pp=(Z+Gamma)/2; Pm=(Z-Gamma)/2
err=lambda A:max(abs(A[i,j]) for i in range(4) for j in range(4))
for a,j in itertools.product(range(4),repeat=2):
    assert err(G[a]*G[j]+G[j]*G[a]-(2*Z if a==j else 0*Z))==0
    assert err(G[a]*Gamma+Gamma*G[a])==0
assert err(C*Gamma-Gamma*C)==0
k=0
for N in [2,6,18,100]:
    for q in [(m.mpf('.5'),)*4,(m.mpf(N)/2-m.mpf('.5'),)*4,(m.mpf('.5'),m.mpf('1.5'),m.mpf('-.5'),m.mpf('-1.5'))] if N>2 else [(m.mpf('.5'),)*4]:
        p=[2*m.pi*v/N for v in q]
        s=[m.sin(v) for v in p]; u=[1-m.cos(v) for v in p]
        b=-1+sum(u); lam=m.sqrt(b*b+sum(v*v for v in s))
        assert abs(lam**2-(1+2*sum(u[i]*u[j] for i in range(4) for j in range(i+1,4))))<m.mpf('1e-110')
        slash=sum((I*s[i]*G[i] for i in range(4)),0*Z)
        H=Gamma*(b*Z+slash)
        assert err(H*H-lam**2*Z)<m.mpf('1e-110')
        for T in [m.mpf('0.25'),m.mpf(2),m.mpf(8)]:
            f=m.tanh(T*lam)/lam
            a=1+f*b
            D=(a*Z+f*slash)/2
            R=m.expm(2*T*H)
            assert err(D-(Pm+Pp*R)*(Z+R)**-1)<m.mpf('1e-100')
            inv=2*(a*Z-f*slash)/(a*a+f*f*sum(v*v for v in s))
            assert err(D*inv-Z)<m.mpf('1e-100')
            g=-(C*D)**-1
            off=2*f*slash*C**-1/(a*a+f*f*sum(v*v for v in s))
            assert err(Pp*g*Pm-Pp*off*Pm)<m.mpf('1e-100')
            k+=1
print(f'{k} literal spin matrix finite heat/inverse/opposite-charge checks PASS')
# Illustrative fixed positive clock, not a substitute for the symbolic theorem
# with actual billX(L). Stable ratio using 1-tanh = 2/(exp(2Tλ)+1).
for n in [12,30,60,120,240]:
    N=2*61*3**n
    p=m.pi/N
    s=m.sin(p)
    b=-1+4*(1-m.cos(p))
    lam=m.sqrt(b*b+4*s*s)
    T=m.ceil(m.log(10+n)**2)
    delt=2/(m.exp(2*T*lam)+1)
    # 1+b/lambda = (sum sin²)/(lambda*(lambda-b)) near negative b.
    a_inf=4*s*s/(lam*(lam-b))
    a=a_inf+(-b/lam)*delt
    f=(1-delt)/lam
    f_inf=1/lam
    ratio=(f/f_inf)*(a_inf*a_inf+f_inf*f_inf*4*s*s)/(a*a+f*f*4*s*s)
    print('depth',n,'time',T,'finite/sign opposite block ratio',m.nstr(ratio,12))
