import numpy as np
from scipy.optimize import brentq
q=np.arange(-20,20)+.5
norm=np.sqrt(sum(x*x for x in np.meshgrid(q,q,q,indexing='ij')))
target=4*np.log(np.tanh(np.pi*norm)).sum()
for N in (4,8,16,32,64):
    p=2*np.pi*(np.arange(N)+.5)/N
    p0=2*np.pi*np.arange(N)/N
    # Slice spatial first axis to avoid 4D high memory.
    T=max(1,np.log(np.log(N)+1)**2); tau=np.tanh(T)
    sums=np.zeros(2)
    P,Q=np.meshgrid(p,p,indexing='ij')
    for pp in p:
        S=1-np.cos(pp)+1-np.cos(P)+1-np.cos(Q)
        w=np.sin(pp)**2+np.sin(P)**2+np.sin(Q)**2
        for j,pt in enumerate((p,p0)):
            x=np.cos(pt)[None,None,:]
            l=np.sqrt(S[...,None]**2+1+w[...,None]-2*S[...,None]*x)
            f=np.tanh(T*l)/l
            G=(tau+(S[...,None]-x)*f)**2+f*f*(w[...,None]+1-x*x)
            assert G.min()>0
            sums[j]+=(np.log(G)+2*np.log(np.cosh(T*l))).sum()
    print('N',N,'T',T,'tuned complete log ratio',2*(sums[1]-sums[0]),'sign limit',target)
for T in (1.,3.,12.,100.):
    tau=np.tanh(T)
    for v in (.1,.03,.01):
        S=1-np.cos(v)+1-np.cos(v/2)
        w=np.sin(v)**2+np.sin(v/2)**2
        def g(x):
            l=np.sqrt(S*S+1+w-2*S*x); f=np.tanh(T*l)/l
            return (tau+(S-x)*f)**2+f*f*(1+w-x*x)
        r=brentq(g,1,1+.02)
        assert abs(r-1-w/2)<4*(S+w)**2
        assert g(1)>0 and g(1+.02)<0
print('uniform root expansion and complete free tuned heat diagnostic PASS')
