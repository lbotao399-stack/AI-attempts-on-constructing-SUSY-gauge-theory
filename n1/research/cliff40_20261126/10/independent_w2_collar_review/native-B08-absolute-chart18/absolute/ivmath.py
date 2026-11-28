from fractions import Fraction as F
from math import factorial,comb
from itertools import combinations_with_replacement
from collections import Counter
import json
N=18; m=F(-1,1259712); h=F(1,64)
def P(x):return (F(x),F(x))
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def sc(a,c):return min(c*a[0],c*a[1]),max(c*a[0],c*a[1])
def sub(a,b):return plus(a,sc(b,-1))
def mul(a,b):
 x=[u*v for u in a for v in b];return min(x),max(x)
def sq(a):return (0 if a[0]<=0<=a[1] else min(a[0]**2,a[1]**2),max(a[0]**2,a[1]**2))
def div(a,b):
 assert b[0]>0
 return mul(a,(1/b[1],1/b[0]))
def quant(a,bits=75):
 D=2**bits;return F((a[0]*D).__floor__(),D),F((a[1]*D).__ceil__(),D)
def at(d,J=32):
 x=F(1,d);a=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(J+1));return a-x**(2*J+3)/(2*J+3),a
pi=plus(sc(at(5),16),sc(at(239),-4))
def C(j):
 if j==0:return P(1)
 if j==N:return P(-1)
 x=(pi[0]+pi[1])*j/(2*N);err=(pi[1]-pi[0])*j/(2*N)
 p=sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(33))
 e=x**66/factorial(66)
 return quant((p-e-err,p+err))
arr=[C(j) for j in range(19)]
def bins(j):return min(j%(2*N),2*N-(j%(2*N)))
time=Counter(bins(2*k+1) for k in range(N)); sp=Counter(bins(2*k) for k in range(N))
