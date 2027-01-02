import numpy as np
for N in (2,4,8,16,32):
    p=2*np.pi*(np.arange(N)+.5)/N
    p0=2*np.pi*np.arange(N)/N
    psp=np.meshgrid(p,p,p,indexing='ij')
    S=sum(1-np.cos(x) for x in psp)
    r=np.sqrt(1+sum(np.sin(x)**2 for x in psp))
    def data(p4):
        x=np.cos(p4)[None,None,None,:]
        b=S[...,None]-x
        l=np.sqrt(S[...,None]**2+r[...,None]**2-2*S[...,None]*x)
        d=(1+b/l)/2
        assert np.min(d)>0
        return b,l,d
    ba,la,da=data(p); bp,lp,dp=data(p0)
    low=S<=.5
    if low.any():
        x=np.cos(p)[None,None,None,:]
        rhs=(r[...,None]-x)*(la+r[...,None]+S[...,None])/(la+r[...,None]-S[...,None])
        assert np.max(np.abs((la+ba-rhs)[low]))<1e-12
    logsgn=2*(np.log(dp).sum()-np.log(da).sum())
    T=max(1,np.log(np.log(N)+1)**2)
    lf=lambda l,d: 2*T*l+np.log(d+(1-d)*np.exp(-4*T*l))
    logheat=2*(lf(lp,dp).sum()-lf(la,da).sum())
    pressure=4*(la.sum()-lp.sum())
    q=np.arange(-20,20)+.5
    norm=np.sqrt(sum(x*x for x in np.meshgrid(q,q,q,indexing='ij')))
    limit=4*np.log(np.tanh(np.pi*norm)).sum()
    print(N, 'log sign/offdiag', logsgn, 'log heat/offdiag', logheat,'Ediag-Eoff',pressure,'limit log sign',limit)
