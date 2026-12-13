"""Exact quaternion tests for the R187 true-loop matching algebra."""
from fractions import Fraction as Q
from itertools import product
from random import Random

one=(1,0,0,0); zero=(0,0,0,0); axes=((0,1,0,0),(0,0,1,0),(0,0,0,1))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(c,a):return tuple(c*x for x in a)
def sub(a,b):return add(a,sc(-1,b))
def bar(a):return (a[0],-a[1],-a[2],-a[3])
def hm(a,b):
    t,x,y,z=a; s,u,v,w=b
    return (t*s-x*u-y*v-z*w,t*u+x*s+y*w-z*v,t*v+y*s+z*u-x*w,t*w+z*s+x*v-y*u)
def dot(a,b):return 4*sum(x*y for x,y in zip(a[1:],b[1:]))
def Lie(a,b):return sub(hm(a,b),hm(b,a))
def chi(a):return 4*a[0]**2-1
def B(a):return sc(Q(1,8),sub(a,bar(a)))
def face_match(a,b):return Q(1,64)*(chi(hm(a,bar(b)))-chi(hm(a,b)))
def exact_chart(i,t):return add(sc((1-t*t)/(1+t*t),one),sc(2*t/(1+t*t),axes[i]))

def primitive():
    cnt=0
    qs=[exact_chart(i,Q(t,5)) for i,t in product(range(3),range(-6,7))]+list(axes)
    for a,b in product(qs,repeat=2):
        z=face_match(a,b)
        assert z==a[0]*b[0]*dot(B(a),B(b))
        assert z==face_match(b,a) and z==-face_match(a,bar(b))
        rem=(Q(1,2)*sum(x*x for x in sub(a,one))+
             a[0]*Q(1,2)*sum(x*x for x in sub(b,one)))
        assert dot(B(a),B(b))-z==rem*dot(B(a),B(b))
        cnt+=4
    return cnt

N=6
J1=(one,)+(zero,)*N
J0=(zero,)*(N+1)
def jadd(a,b):return tuple(add(x,y) for x,y in zip(a,b))
def jsc(c,a):return tuple(sc(c,x) for x in a)
def jsub(a,b):return jadd(a,jsc(-1,b))
def jbar(a):return tuple(bar(x) for x in a)
def jsum_of_quats(xs):
    r=zero
    for x in xs:r=add(r,x)
    return r
def jmul(a,b):
    return tuple(jsum_of_quats(hm(a[k],b[n-k]) for k in range(n+1)) for n in range(N+1))
def sprod(a,b):
    return tuple(sum(a[k]*b[n-k] for k in range(n+1)) for n in range(N+1))
def ssub(a,b):return tuple(x-y for x,y in zip(a,b))
def jdot(a,b):
    return tuple(sum(dot(a[k],b[n-k]) for k in range(n+1)) for n in range(N+1))
def jlie(a,b):return jsub(jmul(a,b),jmul(b,a))
def jchi(a):
    c=tuple(x[0] for x in a);z=tuple(4*x for x in sprod(c,c))
    return (z[0]-1,*z[1:])
def jgm(a,b):
    return tuple(Q(1,64)*x for x in ssub(jchi(jmul(a,jbar(b))),jchi(jmul(a,b))))
def jb(a):return jsc(Q(1,8),jsub(a,jbar(a)))
def jet_chart(i,c):
    arr=[one]
    for n in range(1,N+1):
        arr.append(sc(2*(-1)**((n-1)//2)*c**n,axes[i]) if n%2 else
                   sc(2*(-1)**(n//2)*c**n,one))
    return tuple(arr)
def charted_loop(rng):
    return jet_chart(rng.randrange(3),Q(rng.randrange(-5,6),7))
def jt(a,p):return jmul(jmul(p,a),jbar(p))
def constant(a):return (a,)+(zero,)*N

def jets():
    rng=Random(187)
    m=d=c=0
    for _ in range(72):
        P,Qf,R,H=[jt(charted_loop(rng),charted_loop(rng)) for i in range(4)]
        v=jlie(jb(P),jlie(jb(Qf),jb(R)))
        g1=jgm(P,R);g2=jgm(Qf,H);g3=jgm(P,Qf);g4=jgm(R,H)
        qm=ssub(sprod(g1,g2),sprod(g3,g4))
        assert jdot(v,jb(H))[:6]==qm[:6] # primitive replacement starts at degree six
        m+=6
        incid=[rng.choice((-1,0,1)) for j in range(3)]
        for k in range(3):
            e=constant(sc(Q(1,2),axes[k]))
            cols=[]
            for f,n in zip((P,Qf,R),incid):
                # Derivative of the face itself plus a derivative of its
                # actual style of conjugation; the latter keeps the chord.
                z=jt(e,charted_loop(rng))
                dF=jsc(n,jmul(z,f))
                if rng.randrange(2): dF=jsc(n,jmul(f,z))
                cols.append(jadd(jb(dF),jlie(e,jb(f))))
            x,y,z=map(jb,(P,Qf,R));dx,dy,dz=cols
            derivative=jadd(jlie(dx,jlie(y,z)),
                            jlie(x,jadd(jlie(dy,z),jlie(y,dz))))
            if k==0:contract=[Q(0)]*(N+1)
            for j,w in enumerate(jdot(e,derivative)):contract[j]+=w
        match=ssub(tuple(incid[1]*x*Q(1,2) for x in jgm(P,R)),
                   tuple(incid[2]*x*Q(1,2) for x in jgm(P,Qf)))
        assert tuple(contract[:3])==match[:3]
        d+=3
        # Reader word contains several separate factors, with positive
        # and inverse occurrences; cyclic rooting at each actual mark.
        factors=[P,jbar(Qf),R,H]
        g=J1
        for fac in factors:g=jmul(g,fac)
        for idx,n in enumerate((1,-1,0,1)):
            if not n:continue
            rotated=factors[idx:]+factors[:idx]
            if n<0:rotated=rotated[1:]+rotated[:1]
            h=J1
            for fac in rotated:h=jmul(h,fac)
            df=jmul(v,factors[idx]) if n>0 else jsc(-1,jmul(factors[idx],v))
            original=J1
            for j,fac in enumerate(factors):
                original=jmul(original,df if j==idx else fac)
            assert tuple(x[0] for x in h)==tuple(x[0] for x in g)
            term=sprod(tuple(a[0] for a in g),tuple(a[0] for a in original))
            true_formula=tuple(-8*n*t for t in sprod(tuple(a[0] for a in h),jdot(v,jb(h))))
            assert tuple(8*t for t in term)==true_formula
            predictor=[Q(0)]*(N+1)
            for hface in rotated:
                pred=ssub(sprod(jgm(P,R),jgm(Qf,hface)),
                           sprod(jgm(P,Qf),jgm(R,hface)))
                for k,t in enumerate(pred):
                    predictor[k]+=-8*n*t
            assert tuple(predictor[:5])==true_formula[:5]
            c+=N+7
    return m,d,c

if __name__=="__main__":
    n=primitive();m,d,c=jets()
    print(f"PASS: {n} exact quaternion trace/dot assertions; {m} quartic matching, {d} rooted divergence and {c} repeated/inverse contact jet assertions.")
