#!/usr/bin/env python3
"""Exact R151 finite algebra. Not a simulation or a proof of cutoff-uniform mixing."""
from math import comb
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha1
from itertools import product
import sys

def blob(path):
    b=path.read_bytes()
    return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
pins={
    'marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d',
    'marked_boundary_cross150.md':'511f5cb87c7653d460154547170c112f4163b6b6',
    'near_angular_window.md':'42dd68ec970da91dcce4d638c9515416465b43cd',
    'actual_variance_endpoint.md':'fe2de8ad9142b770af4af3c92f6054351554e8e0',
    'native_stress_candidate111.md':'4bdf72ddcc85b10cab6873270fa63bec573754a5',
    'native_angular_deformation.md':'f38e7df6f5869f622a0190f06e64ad4963336f31',
    'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
}
if len(sys.argv)>1:
    root=Path(sys.argv[1])
    for n,h in pins.items(): assert blob(root/n)==h,n
    print('matched actual pinned source blobs:',len(pins))
def conv(a,b):
    s={}
    for i,x in a.items():
        for j,y in b.items():
            s[i+j]=s.get(i+j,0)+x*y
    return {i:x for i,x in s.items() if x}
def coeff(k,n):
    return Q(2*(-1)**(n+1)*comb(2*k,k-n),n*comb(2*k,k))

sym=0
p={0:Q(1)}; atom={-1:Q(-1,4),0:Q(1,2),1:Q(-1,4)}
for k in range(1,31):
    p=conv(p,atom)
    b=Q(comb(2*k,k),4**k)
    assert p[0]==b and 1/b<=2*k+1
    for n in range(1,k+1):
        assert p[-n]==p[n] and -p[n]/b==n*coeff(k,n)/2
        sym+=1
    for j in range(k):
        assert sum(coeff(k,n)*n**(2*j+1) for n in range(1,k+1))==(j==0)
        sym+=1
assert [coeff(2,n) for n in (1,2)]==[Q(4,3),Q(-1,6)]
print('exact general binomial symbol and odd Taylor checks:',sym,'(degrees 1..30)')

# Exact grid Fourier interpolation, shear contraction, actual integer momentum support.
P=65537
def fq(x):
    x=Q(x);return x.numerator*pow(x.denominator,-1,P)%P
def spectrum(v,w):
    return {n for n in range(len(v)) if sum(x*pow(w,(-n*t)%len(v),P) for t,x in enumerate(v))%P}
rect=0
for N in (8,16,32):
    om=pow(3,(P-1)//N,P); I=pow(3,(P-1)//4,P)
    assert pow(om,N//2,P)==P-1 and I*I%P==P-1
    for k in range(1,min(5,N//2)):
        g=[];eta=[]
        for t in range(N):
            gt=0;et=0
            for n in range(1,k+1):
                for sign in (-1,1):
                    w=pow(om,(sign*n)%N,P)
                    c=fq(coeff(k,n))*sign*pow(2*I,-1,P)%P
                    gt+=c*pow(w,t,P)
                    et+=c*pow(w,t,P)*2*pow((1+pow(w,-1,P))%P,-1,P)
            g.append(gt%P);eta.append(et%P)
        D=lambda a,x:(a[(x+1)%N]-a[(x-1)%N])*fq(Q(1,2))%P
        d=[(g[(x+1)%N]-g[x])%P for x in range(N)]
        assert g[0]==0 and all((eta[t]+eta[(t-1)%N])*fq(Q(1,2))%P==g[t] for t in range(N))
        assert all(D(eta,x)==d[x] for x in range(N))
        sup={a%N for a in range(-k,k+1) if a}
        assert all(spectrum(v,om)==sup for v in (g,eta,d))
        Vi=lambda x,y:(17*x*x+y+x*y)%P
        Vj=lambda x,y:(2*x+13*y*y-7*x*y)%P
        def F(x,y,h):
            x%=N;y%=N;return ((x+2)**(2+h)+(y+1)**3+7*x*y*(h-2)+13*x*x*y-4*y**(2+h))%P
        # U_mu,nu; all diagonal inputs genuinely present, E_ij skew changes sign.
        def U(x,y,mu,nu):
            if mu==nu:return F(x,y,2+mu)
            return F(x,y,0)+(1 if (mu,nu)==(0,1) else -1)*F(x,y,1)
        def J(x,y,nu):
            return (Vi(x,y) if nu==0 else Vj(x,y))-fq(Q(1,2))*(
                U(x+1,y,0,nu)-U(x-1,y,0,nu)+U(x,y+1,1,nu)-U(x,y-1,1,nu))
        A=B=0
        for x,y in product(range(N),repeat=2):
            A+=-eta[y]*J(x,y,0)+eta[x]*J(x,y,1)
            B+=eta[x]*Vj(x,y)-eta[y]*Vi(x,y)+(d[x]-d[y])*F(x,y,0)+(d[x]+d[y])*F(x,y,1)
            rect+=1
        assert (A-B)%P==0
print('periodic finite-field shear/stress checks:',rect,'sites; no zero/Nyquist source modes')

# Exact local shift improvement and transverse summation by parts on full grids.
D6={1:Q(3,4),-1:Q(-3,4),2:Q(-3,20),-2:Q(3,20),3:Q(1,60),-3:Q(-1,60)}
pm={-2:Q(1,30),-1:Q(-3,10),0:Q(8,15),1:Q(-3,10),2:Q(1,30)}
Qshift=conv({0:Q(1,2),1:Q(1,2)},pm)
assert sum(Qshift.values())==sum(i*x for i,x in Qshift.items())==0
assert conv({0:1,-1:-1},Qshift)=={i:x for i in range(-3,4) if (x:=D6.get(i,0)-{1:Q(1,2),-1:Q(-1,2)}.get(i,0))}
nlocal=0
for N in (9,13,18):
    C=lambda x,y: Q(((x%N)**2+3*(y%N)+7*(x%N)*(y%N))%23-10,7)
    v=lambda x,y: Q(((x%N)**3-13*(y%N)+2*(x%N)*(y%N))%17-8,5)
    j1=Q(0);j2=Q(0)
    for x,y in product(range(N),repeat=2):
        for nu,(dx,dy) in enumerate(((1,0),(0,1))):
            def op(f,w,s=0): return sum(a*f(x+(s+i)*dx,y+(s+i)*dy) for i,a in w.items())
            def B(s):return Q((((x+s*dx)%N)**2-3*((y+s*dy)%N)**3+nu)%11-4,9)
            def G(s):return (C(x+s*dx,y+s*dy)+C(x+(s+1)*dx,y+(s+1)*dy))/2-B(s)+op(C,Qshift,s)
            assert op(C,D6)==B(0)-B(-1)+G(0)-G(-1)
            e=Q(-(y*y%N) if nu==0 else x*x%N,3)  # transverse nonconstant
            j1+=v(x,y)*e*op(C,D6)
            j2-=C(x,y)*e*op(v,D6)
            nlocal+=1
    assert j1==j2
print('rational full local improved contacts and transverse IBP:',nlocal,'site-directions')
