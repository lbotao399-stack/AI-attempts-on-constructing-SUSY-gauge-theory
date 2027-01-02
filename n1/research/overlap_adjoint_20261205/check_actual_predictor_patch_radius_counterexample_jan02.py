from fractions import Fraction as F
from itertools import product
from collections import Counter
L,J=3,6
r1,r2=(J+3)*L-1,(J+3)*L
primitive=lambda x:F(x*(x-1)*(2*x-1),6)
counts=Counter(map(sum,product(range(-(L-1)//2,(L-1)//2+1),repeat=J)))
ws={x:F(v,L**J) for x,v in counts.items()}
sm2=sum(w*x*x for x,w in ws.items())
sm4=sum(w*x**4 for x,w in ws.items())
def m(r,p): return sum(F(x**p,2*r+1) for x in range(-r,r+1))
def u(r, X, ax,ay):
    # potential A_1(x,y)=x^2 y^4; A_2=A_3=A_4=0.
    # Exact mean of full rectangle pair transport, after all 24 orders.
    EF=sum(primitive(X+d)/F(2*r+1) for d in range(-r,r+1))
    mu=m(r,4)
    return -F(1,2)*((EF-primitive(ax))*(ay**4+mu)-(EF-primitive(X))*mu)
def q(r):
    return sum(wx*wy*((primitive(L+x)-primitive(x))*y**4 +u(r,0,x,y)-u(r,L,L+x,y))
               for x,wx in ws.items() for y,wy in ws.items())
q1,q2=q(r1),q(r2)
pred= -F(L,2)*(sm2*(m(r2,4)-m(r1,4)) - sm4*(m(r2,2)-m(r1,2)))
assert q2-q1==pred and pred !=0
print('L,J=',L,J,'radii',r1,r2,'draw moments',sm2,sm4)
print('Q1 smaller radius',q1,'Q1 larger radius',q2,'difference',pred)
