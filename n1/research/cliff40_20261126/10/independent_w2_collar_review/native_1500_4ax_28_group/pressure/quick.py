from mixed4 import *
import numpy as np
from scipy.special import iv
from math import log
D=16
def W(k):
 a=iv(np.arange(1,2*D+6),k)/iv(1,k)
 return lambda shift:np.array([[sum(sum((h+1)*a[h] for h in range(abs(t-shift),t+shift+1,2)) for t in range(abs(i-j),i+j+1,2)) for j in range(D)] for i in range(D)])
def m(k,x):
 w=W(k);w0=w(0);w1=w(1)/2;w2=(w(2)+w0)/4
 v=iv(np.arange(1,D+1),x)/iv(1,x)
 a=iv(np.arange(D),x)/iv(1,x)
 b=iv(np.arange(2,D+2),x)/iv(1,x)
 P=lambda mods,ks:np.linalg.multi_dot([mods[0],np.diag(ks[0]),mods[1],np.diag(ks[1]),mods[2],np.diag(ks[2]),mods[3]])[0,0]
 z=P([w0]*4,[v]*3)
 E=lambda i,r:P([r if j==i else w0 for j in range(4)],[v]*3)/z
 C=lambda i:P([w0]*4,[(a+b)/2-v/x if j==i else v for j in range(3)])/z
 ou,inn=E(0,w1),E(1,w1)
 co,ci=C(0),C(1)
 h=2*k*(ou+inn)+x*(2*co+ci)-log(z)-4*log(2*iv(1,k)/k)-3*log(2*iv(1,x)/x)
 return ou,inn,(4*E(0,w2)-1)/3,(4*E(1,w2)-1)/3,co,ci,h
A=lambda k:iv(2,k)/iv(1,k)
z=lambda k:2*iv(1,k)/k
mu=A(29);D0=29*mu-log(z(29));v0=1-4*mu/29
def f(k,x):
 m1,m2,r1,r2,c0,c1,h=m(k,x)
 B=8*sum(n*mu**a*m1**b*m2**c*([1,c0,c1][e]) for (a,b,c,e),n in tab.items())-nP*h-nU*D0
 for row,n in rows.items():
  q=8*sum(m*mu**a*m1**b*m2**c for (a,b,c),m in row)
  v=48*sum(m*(1-v0**a*r1**b*r2**c) for (a,b,c),m in row)
  B+=n*(log(z(q))+A(32)*v/64)
 return B/(3*N**3)
print(max((f(k,x),k,x) for k in range(14,29) for x in range(5,13)))
