
import numpy as np,os,itertools,time
np.set_printoptions(precision=15)
for N in [16,20,24,32,40,48,64,80,96,128]:
 p=(2*np.arange(N)+1)*np.pi/N
 c=np.cos(p);s=np.sin(p)
 # spatial p1,p2,p3 grid; no 4D allocation
 cs=c[:,None,None]+c[None,:,None]+c[None,None,:]
 ss=s[:,None,None]**2+s[None,:,None]**2+s[None,None,:]**2
 c12=c[:,None,None]*c[None,:,None]
 rr=np.array([r for r in [4,6,8,12,16]if r<=N//2])
 P=np.zeros(len(rr));L=np.zeros(len(rr))
 for i in range(N):
  B=3-cs-c[i];om=np.sqrt(B*B+ss+s[i]**2);h=om+B
  P-=s[i]*np.sin(rr*p[i])*np.sum(1/h)/N**4
  L+=s[i]*np.sin(rr*p[i])*np.sum(c12/(om*h*h))/N**4
 print("N",N,"r",rr,"P",P,"chi",(-P*np.pi**2*rr**3),"L",L,flush=True)


