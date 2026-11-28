import numpy as np

def reference(N, m):
    grid=np.arange(N)
    k=np.asarray(np.meshgrid(grid,grid,grid,indexing='ij')).reshape(3,-1).T*2*np.pi/N
    k=k[1:]
    a=1-np.cos(k);w=a.sum(axis=1); ss=(np.sin(k)**2).sum(axis=1)
    b=1+m+w
    wb=np.arccosh(1+w);wf=np.arccosh((b*b+1+ss)/(2*b))
    h2=np.cos(k/2)**2
    E=(w+2)*np.sum(h2*(w[:,None]-a),axis=1)
    B=sum(h2[:,j]*np.sin(k[:,i])**2+h2[:,i]*np.sin(k[:,j])**2 for i in range(3) for j in range(i+1,3))
    ar=(b-np.cosh(wf))/np.sinh(wf);r=np.sinh(wb)/np.sinh(wf)
    pref=3/(N**3*b*np.sinh(wb)*np.sinh(N*wb/2)*np.cosh(N*wf/2))
    def read(t):
      h=N/2-t
      x=np.cosh(wb*h)*np.cosh(wf*h)
      y=np.sinh(wb*h)*np.sinh(wf*h)
      z=np.cosh(wb*h)*np.sinh(wf*h)
      vals=np.array([np.sum(-pref*(E-B)*ar*z),np.sum(pref*((E+B)*x+2*B*r*y)),np.sum(pref*(E*x+B*r*y)),np.sum(-pref*E*ar*z),np.sum(-pref*(E-B)*x),np.sum(pref*(E+B)*ar*z)])
      b0=1+m
      U=(b0**(N-t-1)+b0**(t-1))/(2*(b0**N+1))
      scalar=(b0**(N-t-1)-b0**(t-1))/(2*(b0**N+1))
      vals+=np.array([-12*scalar,36*U,24*U,-24*scalar,-12*U,36*scalar])/N**4
      return vals
    t=N//3
    vals=read(t);der=(read(t+1)-read(t-1))/2
    c1,c2=vals[:2];tau1,tau2,s1,s2=der[2:]
    delta=c1*tau2-c2*tau1
    numer=s2*tau1-s1*tau2
    return [numer/delta,delta,numer,c1,c2,tau1,tau2,s1,s2]

if __name__=='__main__':
  for N in [12,18,24,30,33,36,39,42,48,60,72]:
    for m in [-1/2592,0,1/2592]:
      print(N,m,reference(N,m)[:3])
