"""Fail-closed pinned native Ward raw reducer, exact rational arithmetic only."""
from fractions import Fraction as Q
from itertools import product
ORIGINS=(0,21,111,126)
DECKS=('electric','magnetic','full')
MARKS=('chi0','chi1','T0','T1','S0','S1')
CONVENTION='9862aa2a5fe6493ebf35960501100dab6570dc5f:N6:AP:oriented-Pf-and-raw-cofactor'
def fields(x,keys):
 if type(x) is not dict or set(x)!=set(keys):raise ValueError(f'expected exactly {tuple(keys)}')
def q(x):
 if type(x) not in (int,str,Q):raise ValueError('exact rational required')
 return Q(x)
def law(l):
 fields(l,('source','beta','mass','envelope_id'))
 if l['source']!=CONVENTION or type(l['envelope_id']) is not str or not l['envelope_id']:
  raise ValueError('wrong convention or missing envelope identity')
 return l['source'],q(l['beta']),q(l['mass']),l['envelope_id']
def box(x):
 if type(x) not in (list,tuple) or len(x)!=2:raise ValueError('interval pair required')
 a,b=map(q,x)
 if a>b:raise ValueError('reversed interval')
 return a,b
def pt(x):return(x,x)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 v=[x*y for x,y in product(a,b)];return min(v),max(v)
def ab(a):return max(map(abs,a))
def gap(a):return max(a[0],-a[1],Q(0))
def div(a,b):
 if gap(b)==0:return None
 return mul(a,(1/b[1],1/b[0]))
def wedge(h):
 c0,c1,t0,t1,s0,s1=(h[k] for k in MARKS)
 return sub(mul(c0,t1),mul(c1,t0)),sub(mul(s1,t0),mul(s0,t1))
def decks(x,scalar):
 fields(x,DECKS)
 for d in DECKS:fields(x[d],MARKS)
 return {d:{k:scalar(x[d][k]) for k in MARKS} for d in DECKS}
def finish(z,h,scope):
 sep=gap(z)>0
 # The ratio algebra may cancel z^2, but native normalization requires z!=0.
 return {'signed_vacuum':z,'scope':scope,'decks':{d:{
  'signed_means':{k:div(v,z) for k,v in h[d].items()} if sep else None,
  'raw_D':D,'raw_B':B,'D':div(D,mul(z,z)) if sep else None,
  'B':div(B,mul(z,z)) if sep else None,'ratio':div(B,D) if sep else None
 } for d in DECKS for D,B in (wedge(h[d]),)}}
def reduce_rows(p):
 fields(p,('kind','law','rows'))
 if p['kind']!='native_raw_cofactors':raise ValueError('no per-field ratios or inverse/unweighted fallback')
 l=law(p['law']); rows=p['rows']
 if not isinstance(rows,list) or not rows:raise ValueError('empty rows')
 keys=set(); z=Q(0); h={d:dict.fromkeys(MARKS,Q(0)) for d in DECKS}
 for row in rows:
  fields(row,('id','law','envelope','oriented_pf','origins'))
  i=row['id']
  if type(i) is not str or not i or i in keys or law(row['law'])!=l:raise ValueError('duplicate or cross-law row')
  keys.add(i)
  e=q(row['envelope']); P=q(row['oriented_pf'])
  if e<=0:raise ValueError('no fallback for nonpositive envelope')
  fields(row['origins'],map(str,ORIGINS))
  z+=P/e
  for o in ORIGINS:
   c=decks(row['origins'][str(o)],q)
   for d in DECKS:
    for k in MARKS:h[d][k]+=c[d][k]/(4*e)
 return finish(pt(z/len(rows)),{d:{k:pt(x/len(rows)) for k,x in a.items()} for d,a in h.items()},'finite rows only; no ensemble CI')
def audited_joint_box(p):
 fields(p,('kind','law','certificate_id','plus','minus','reported_signed_vacuum'))
 if p['kind']!='external_joint_interval' or type(p['certificate_id']) is not str or not p['certificate_id']:
  raise ValueError('require independently verified joint intervals')
 l=law(p['law'])
 for side in ('plus','minus'):
  fields(p[side],('law','vacuum','raw'))
  if law(p[side]['law'])!=l:raise ValueError('different mass, law or envelope')
 pz,nz=(box(p[s]['vacuum']) for s in ('plus','minus'))
 if min(pz[0],nz[0])<0:raise ValueError('negative vacuum split components')
 zs=sub(pz,nz);za=add(pz,nz)
 # A reported z may not silently tighten or replace Z+ - Z-.
 if box(p['reported_signed_vacuum'])!=zs:raise ValueError('inconsistent signed normalization')
 A,N=(decks(p[s]['raw'],box) for s in ('plus','minus'))
 return {'signed':finish(zs,{d:{k:sub(A[d][k],N[d][k]) for k in MARKS} for d in DECKS},
                           'conditional on external joint certificate'),
         'abs_vacuum':za,'certificate_verification':'not performed by arithmetic checker'}
def transfer(abs_normalized,delta,declared_max=None):
 """Transfer only certified abs-normalized mark boxes and uniform normalized sign error."""
 d=q(delta)
 if d<0:raise ValueError('negative error allowance')
 aa=decks(abs_normalized,box)
 out={}
 for deck in DECKS:
  a=aa[deck]; M=max(map(ab,a.values()))
  if declared_max is not None and M>q(declared_max):raise ValueError('supplied abs mark exceeds certified cap')
  if declared_max is not None:M=q(declared_max)
  e=4*M*d+2*d*d
  D,B=wedge(a)
  Ds,Bs=add(D,(-e,e)),add(B,(-e,e))
  out[deck]={'D_abs':D,'B_abs':B,'D_signed':Ds,'B_signed':Bs,'wedge_error':e,
             'ratio_signed':div(Bs,Ds),'ratio_sign_transfer_error':
                 (e+ab(div(B,D))*e)/(gap(D)-e) if gap(D)>e else None}
 return out

def beta8_transfer(p,receipt_bytes):
 from hashlib import sha256
 fields(p,('kind','law','certificate_id','abs_normalized'))
 if p['kind']!='native_abs_mark_boxes' or type(p['certificate_id']) is not str or not p['certificate_id']:
  raise ValueError('expected independently verified original absolute-mean boxes')
 if sha256(receipt_bytes).hexdigest()!='404b17ecb009c4f580b11c0fad53b98099077000169384537e2fe58a402e1bd5':
  raise ValueError('signed-transfer proof receipt pin mismatch')
 _,beta,mass,env=law(p['law'])
 if beta!=8 or abs(mass)>Q(1,41472) or env!='original_beta8_wilson_abs_native_pf':
  raise ValueError('sign-transfer certificate does not cover this fixed bare law')
 return {'scope':'conditional on external same-law absolute-mean intervals; pinned transfer includes Z_signed>0',
     'certificate_verification':'caller-supplied absolute boxes not authenticated here',
     'decks':transfer(p['abs_normalized'],Q('2.825e-484'),Q('1.413e10'))}
