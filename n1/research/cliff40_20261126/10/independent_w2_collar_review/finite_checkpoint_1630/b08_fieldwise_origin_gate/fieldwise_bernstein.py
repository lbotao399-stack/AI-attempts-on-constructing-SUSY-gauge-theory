"""Strict four-origin fieldwise Bernstein enclosure; never an ensemble gate."""
from fractions import Fraction as F
from math import comb
import argparse,json,re
Z=(F(0),F(0))
ORIGINS=('0','21','111','126')
MARKS=('chi0','chi1','T0','T1','S0','S1')
def rat(v):
 if type(v) is int:return F(v)
 if not isinstance(v,str) or not re.fullmatch(r'[+-]?[0-9]+(?:/[1-9][0-9]*)?',v):raise ValueError('exact rational required')
 return F(v)
def it(v):
 if not isinstance(v,list): x=rat(v);return x,x
 if len(v)!=2:raise ValueError('invalid interval')
 a,b=map(rat,v)
 if a>b:raise ValueError('inverted interval')
 return a,b
def ad(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def sc(c,x):return (c*x[0],c*x[1]) if c>=0 else (c*x[1],c*x[0])
def mu(x,y):
 q=[a*b for a in x for b in y];return min(q),max(q)
def hull(x):return min(q[0] for q in x),max(q[1] for q in x)
def sgn(x):return 'POSITIVE' if x[0]>0 else 'NEGATIVE' if x[1]<0 else 'UNKNOWN'
def mono_to_bern(A):
 n=len(A)-1
 return [sumI(sc(F(comb(i,k),comb(n,k)),A[k]) for k in range(i+1)) for i in range(n+1)]
def sumI(arr):
 x=Z
 for y in arr:x=ad(x,y)
 return x
def elevate(A,n):
 while len(A)<n+1:
  d=len(A)
  A=[A[0]]+[ad(sc(F(k,d),A[k-1]),sc(F(d-k,d),A[k])) for k in range(1,d)]+[A[-1]]
 return A
def poly_ad(A,B):
 n=max(len(A),len(B))-1
 return [ad(x,y) for x,y in zip(elevate(A,n),elevate(B,n))]
def poly_prod(A,B):
 n,m=len(A)-1,len(B)-1
 return [sumI(sc(F(comb(n,i)*comb(m,k-i),comb(n+m,k)),mu(A[i],B[k-i]))
  for i in range(max(0,k-m),min(k,n)+1)) for k in range(n+m+1)]
def parse(p):
 if set(p)!={'mono','remainder'} or not isinstance(p['mono'],list) or not p['mono']:raise ValueError('polynomial fields incomplete')
 e=rat(p['remainder'])
 if e<0:raise ValueError('nonnegative uniform error required')
 return [ad(x,(-e,e)) for x in mono_to_bern(list(map(it,p['mono'])))]
def parts(A):
 left=[A[0]];right=[A[-1]]
 while len(A)>1:
  A=[sc(F(1,2),ad(x,y)) for x,y in zip(A,A[1:])]
  left.append(A[0]);right.append(A[-1])
 return left,right[::-1]
def gate(A,limit):
 q=hull(A); s=sgn(q)
 if s!='UNKNOWN' or not limit:return q,s
 l,sl=gate(parts(A)[0],limit-1); r,sr=gate(parts(A)[1],limit-1);z=hull([l,r])
 return z,sl if sl==sr else 'UNKNOWN'
def quotient(X,Y):
 if Y[0]<=0<=Y[1]:return None
 return mu(X,(1/Y[1],1/Y[0]))
def run(packet,depth=0):
 if set(packet)!={'scope','field','deck','mass_cell','origins','P'}:raise ValueError('packet fields')
 if packet['scope']!='N6_AP_POINTWISE_ONLY' or not isinstance(packet['field'],str) or not packet['field']:raise ValueError('scope/field')
 if packet['deck'] not in ('electric','magnetic','full'):raise ValueError('non-native deck')
 l,r=map(rat,packet['mass_cell'])
 if not l<r or not 0<=depth<=12:raise ValueError('mass cell / split budget')
 if set(packet['origins'])!=set(ORIGINS):raise ValueError('four original origin labels required')
 if any(set(v)!=set(MARKS) for v in packet['origins'].values()):raise ValueError('missing native channel')
 P=parse(packet['P']); A={}
 for tag in MARKS:
  Q=[Z]
  for s in ORIGINS:Q=poly_ad(Q,[sc(F(1,4),x) for x in parse(packet['origins'][s][tag])])
  A[tag]=Q
 def det(a,b,c,d):
  return poly_ad(poly_prod(A[a],A[b]),[neg(x) for x in poly_prod(A[c],A[d])])
 d=det('chi0','T1','chi1','T0');b=det('S1','T0','S0','T1')
 gD,sD=gate(d,depth);gB,sB=gate(b,depth);gP,sP=gate(P,depth)
 return {'scope':'POINTWISE_ONLY_NEVER_ENSEMBLE','field':packet['field'],'deck':packet['deck'],
 'P':box(gP),'P_sign':sP,'raw_averaged_marks':{k:box(hull(v)) for k,v in A.items()},
 'marks_normalized':{k:box(q) for k,v in A.items() if (q:=quotient(hull(v),gP)) is not None},
 'D_raw':box(gD),'D_sign':sD,'B_raw':box(gB),'B_sign':sB,
 'D_normalized':box(quotient(gD,mu(gP,gP))) if sP!='UNKNOWN' else None,
 'B_normalized':box(quotient(gB,mu(gP,gP))) if sP!='UNKNOWN' else None,
 'B_over_D':box(quotient(gB,gD)) if sP!='UNKNOWN' and sD!='UNKNOWN' else None}
def box(x):return None if x is None else list(map(str,x))
if __name__=='__main__':
 import sys
 if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('packet');ap.add_argument('--depth',type=int,default=0)
 a=ap.parse_args();print(json.dumps(run(json.load(open(a.packet)),a.depth),indent=2))
