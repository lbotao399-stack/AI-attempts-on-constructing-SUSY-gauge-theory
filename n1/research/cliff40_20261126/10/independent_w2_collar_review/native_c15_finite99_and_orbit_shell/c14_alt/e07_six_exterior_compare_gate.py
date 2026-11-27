from decimal import Decimal as D,localcontext
from itertools import product
from pathlib import Path
import re
num=r'([-+.0-9eE]+)'
def fetch(f):
 s=Path(f).read_text()
 a,b=map(D,re.search('actual six-link ratio '+num+' '+num,s).groups())
 x,y=map(D,re.search('actual native uncut six-link denominator interval in common bare Wilson normalization scale '+num+' '+num,s).groups())
 assert a<=b and 0<x<=y
 return (a,b),(x,y)
with localcontext() as ctx:
 ctx.prec=65
 N,X=fetch('e07_join_six_signed.txt')
 P,Y=fetch('e07_sixth_alt_signed_checked.txt')
 assert N[1]<0<P[0]
 dh=D('-.000055902197393591522268833049020294268')-D('-.00005775381823562063392914012809854064')
 ep=D('2e-7')
 lo=(dh-ep).exp()*Y[0]/X[1]; hi=(dh+ep).exp()*Y[1]/X[0]
 R=[a+w*b for a,b,w in product(N,P,(lo,hi))]
 print('literal six conditional scores then physical marginal t1/t2 ratio',N,P,lo,hi)
 print('paired originals signed numerator / actual t2 uncut density interval',min(R),max(R))
 assert 0<lo<hi
