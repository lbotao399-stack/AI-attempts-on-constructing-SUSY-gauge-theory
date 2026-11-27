"""Exact fixed-output unnormalized signed Ward margin (no sample or archive inference)."""
from fractions import Fraction as Q
from itertools import product
import json
from raw_ward_estimator import add,sub,mul,gap,div,box
M=Q(5860000); BIAS=Q('1e-23'); NU=Q('1e-494')
def exact_D(c,t):
 x0,x1=c;t0,t1=t
 return sub(mul(x0,t1),mul(x1,t0))
def cut_expand(x,extra=BIAS):
 b=box(x);return (b[0]-extra,b[1]+extra)
def conditioned(c,t,*,pivot=0,adjusted=None):
 """c,t are E_abs[sign(P)*clip(O)] boxes for one fixed original deck.
    adjusted: optional separately verified c-lambda*t contrast boxes for both coordinates.
 """
 c,t=tuple(map(cut_expand,c)),tuple(map(cut_expand,t));lam=Q(pivot)
 d=exact_D(c,t)
 if adjusted is not None:
  # Contrast formed from identical same-law clipped channel variables; tail
  # follows from both independent channel remainder bounds by triangle inequality.
  L=tuple(cut_expand(u,(1+abs(lam))*BIAS) for u in adjusted)
  natural=tuple(sub(u,mul((lam,lam),v)) for u,v in zip(c,t))
  L=tuple((max(x[0],y[0]),min(x[1],y[1])) for x,y in zip(L,natural))
  if any(x[0]>x[1] for x in L):raise ValueError('incompatible contrast boxes')
  b=exact_D(L,t);d=(max(d[0],b[0]),min(d[1],b[1]))
  if d[0]>d[1]:raise ValueError('incompatible determinant boxes')
 z=(1-2*NU,1)
 return {'D_over_abs_partition_sq':d,'signed_D':div(d,mul(z,z)),
         'sign':1 if d[0]>0 else -1 if d[1]<0 else None}
def det_error(a,b,u,v,e):
 # Componentwise center-specific enclosure: ||delta c||∞,||delta t||∞ ≤ e.
 S=sum(map(abs,(a,b,u,v)))
 return S*e+2*e**2
def sufficient_n(cap,half,claims):
 n=0
 while (1<<n)<40*claims:n+=1
 x=2*n*(cap/half)**2
 return (x.numerator+x.denominator-1)//x.denominator
def main():
 rho=Q(68,10**7);V=1296;T=32;eta=Q(1,41472)
 R=(Q(141200561,467026560)+Q(T,V)+(Q(1,V)+Q(V-1,V*2**16))/rho)/(1-eta*T)
 assert R<117 and M*M>1412**2*117/rho
 assert Q('1e5062')*Q('1e-14309')/Q('1e-9224')==BIAS
 # Four y_i per mass for D only. Phase-2, not the existing v2 logs.
 n_old=sufficient_n(Q(14120000000),Q('1e-4'),111)
 n_new=sufficient_n(M,Q('1e-4'),12)
 # Same fixed-output conditional control; generic mark-box errors admit zero;
 # independent preregistered residual contrast resolves it with much smaller width.
 p=conditioned([['.00999','.01001'],['.00989','.00991']],
               [['.0199','.0201'],['.0199','.0201']],pivot='1/2')
 q=conditioned([['.00999','.01001'],['.00989','.00991']],
               [['.0199','.0201'],['.0199','.0201']],pivot='1/2',
               adjusted=[['-.000001','.000001'],['-.000101','-.000099']])
 assert p['sign'] is None and q['sign']==1
 assert q['D_over_abs_partition_sq'][0]>Q('1.949e-6')
 x=tuple(map(Q,('.01','.0099','.02','.02')))
 e=Q('3e-5'); margin=Q('2e-6')
 assert det_error(*x,e)<margin
 print(json.dumps(dict(source_scope='same native N6 bare Beta8 cap, no physical observed boxes',
  clip=int(M),uniform_clipping_bias_per_coordinate=str(BIAS),old_sufficient_independent_chains_for_coordinate_1e_4=n_old,
  D_only_sufficient_chains_new_clip_for_coordinate_1e_4=n_new,
  K8_still_vacuous=True,synthetic_uniform_box_D=[float(v) for v in p['D_over_abs_partition_sq']],
  synthetic_direct_contrast_D=[float(v) for v in q['D_over_abs_partition_sq']],
  synthetic_small_center_D=float(margin),synthetic_accepted_coordinate_halfwidth=float(e),
  synthetic_center_specific_error=float(det_error(*x,e))),indent=2))
if __name__=='__main__':main()
