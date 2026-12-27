# PR #938 exact source-contact correspondence: free, one/two labels, MOVE, ETA.
# Run: python3 -I -B -W error check_overlap_ward_contacts_exact_dec26.py \
#   check_overlap_ward_numbers_dec26.py check_overlap_current_contacts_dec26.py
# All polynomial coefficients over Q(i), no floating-point evaluations.
import sys, hashlib
from pathlib import Path
if not __debug__: raise RuntimeError('Assertions must be enabled')
source=Path(sys.argv[1]).read_bytes()
pred=Path(sys.argv[2]).read_bytes()
assert hashlib.sha1(b'blob %d\0'%len(pred)+pred).hexdigest()=='77668d2fc0d20de09f185238dfedf327be0d7ed1'
# The exact closed tensor formulas below are transcriptions of the pinned
# predecessor. The explicit spinor conventions are inherited from
# check_overlap_composite_step_dec25.py, check_overlap_supercharge_action_dec25.py
# and check_overlap_coinciding_ward_dec25.py.

from sympy import QQ_I as Q, QQ, Matrix, I, Rational
from itertools import product, permutations
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import numpy as np
def arr(shape):
 a=np.empty(shape,dtype=object);a.fill(Q(0));return a
def qarray(a):return np.vectorize(lambda t:Q(t))(np.array(a,dtype=object))
def eye(n):
 a=arr((n,n))
 for i in range(n):a[i,i]=Q(1)
 return a
def mix(spec,*args):
 left,out=spec.split('->'); labels=left.split(',')
 # resolve ellipsis by common trailing labels not in rule
 if '...' in spec:
  n=max(len(a.shape)-len(l.replace('...','')) for a,l in zip(args,labels))
  more=''.join(chr(945+i) for i in range(n))
  labels=[l.replace('...',more) for l in labels];out=out.replace('...',more)
 ts=[]; dims={}
 for a,l in zip(args,labels):
  a=np.asarray(a,dtype=object)
  assert len(l)==a.ndim,(l,a.shape,spec)
  u=list(dict.fromkeys(l));d={}
  for k in np.ndindex(a.shape):
   if not a[k]:continue
   m=dict(zip(l,k))
   if any(m[x]!=j for x,j in zip(l,k)):continue
   d[tuple(m[x] for x in u)]=a[k]
  for x,s in zip(l,a.shape):
   assert x not in dims or dims[x]==s
   dims[x]=s
  ts.append((''.join(u),d))
 if any(not d for l,d in ts):return arr(tuple(dims[x] for x in out))
 while len(ts)>1:
  # choose pair of tensors with small joined support; prefer shared axes
  def cost(ij):
   i,j=ij;l,d=ts[i];m,e=ts[j];shared=set(l)&set(m)
   return len(d)*len(e)/max(1,prod(dims[x] for x in shared))
  from math import prod
  i,j=min(((i,j) for i in range(len(ts)) for j in range(i+1,len(ts))),key=cost)
  l,d=ts[i];m,e=ts[j];shared=[x for x in l if x in m]
  others=''.join(x for h,(p,_) in enumerate(ts) if h not in (i,j) for x in p)+out
  u=''.join(x for x in dict.fromkeys(l+m) if x in others)
  idx=defaultdict(list)
  for k,v in e.items():idx[tuple(k[m.index(x)] for x in shared)].append((k,v))
  z=defaultdict(lambda:Q(0))
  for k,v in d.items():
   for k2,v2 in idx[tuple(k[l.index(x)] for x in shared)]:
    merged=dict(zip(l,k));merged.update(zip(m,k2));z[tuple(merged[x] for x in u)]+=v*v2
  ts=[t for h,t in enumerate(ts) if h not in (i,j)]+[(u,{k:v for k,v in z.items() if v})]
  if not ts[-1][1]:return arr(tuple(dims[x] for x in out))
 l,d=ts[0]; ans=arr(tuple(dims[x] for x in out))
 for k,v in d.items():ans[tuple(k[l.index(x)] for x in out)]+=v
 return ans
sigma=[qarray([[0,1],[1,0]]),qarray([[0,0],[0,0]]),qarray([[1,0],[0,-1]])]
sigma[1][0,1]=Q(0,-1);sigma[1][1,0]=Q(0,1)
Z=arr((2,2));ONE=eye(4);TWO=eye(2)
G=[np.block([[Z,s*Q(0,-1)],[s*Q(0,1),Z]]) for s in sigma]+[np.block([[Z,TWO],[TWO,Z]])]
B=-G[3]@G[1]
VEC=np.array([(g@B)[:2,2:] for g in G],dtype=object)
EPS=[B[:2,:2],B[2:,2:]]
inv=Matrix([[(Rational(str(v.x))+I*Rational(str(v.y))) for v in row] for row in VEC.reshape(4,4).T]).inv()
BASE=arr((4,2,2))
for a,b in product(range(4),repeat=2):
 z=inv[a,b]; re,im=z.as_real_imag();BASE.reshape(4,4)[a,b]=Q(QQ.from_sympy(re),QQ.from_sympy(im))
SPIN=[np.array([[(a@b-b@a)[sl,sl]/4 for b in G] for a in G],dtype=object) for sl in (slice(0,2),slice(2,4))]
EPS4=arr((4,)*4)
for p in permutations(range(4)):EPS4[p]=Q((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)))


A=1; ORIENT=1
LAMBDA, FLUX_R = [], []                     # rbar Lambda, r Lambdabar and the flux on R by (17)
for _side in (0, 1):
    _low, _flux = arr((2,8)), arr((4,2,8))
    for _n, _unit in enumerate(eye(8).reshape(8, 4, 2)):
        _j = mix('mbc,ma->bca', VEC, _unit)
        if _side == 0:
            _skew = (_j - _j.transpose(2, 1, 0)) / 2            # J_{[b|c|a]} = r eps_{ab} Lbar_c
            _low[:, _n] = _skew[0, :, 1] / EPS[0][1, 0]
            _q = _j - mix('ab,c->bca', EPS[0], _low[:, _n])*Q(4)/3
        else:
            _skew = (_j - _j.transpose(0, 2, 1)) / 2            # Jbar_{b[cd]} = rbar eps_{dc} L_b
            _low[:, _n] = _skew[:, 0, 1] / EPS[1][1, 0]
            _q = -_j + mix('dc,b->bcd', EPS[1], _low[:, _n])*Q(4)/3
        _flux[:, :, _n] = mix('mbc,bca->ma', BASE, _q)
    LAMBDA.append(_low.reshape(2, 4, 2))
    FLUX_R.append(_flux.reshape(4, 2, 4, 2))

# q_g J_{mu a} = [g, mu, a, k] d_k (r phibar), and the mirror image
FLUX_J = [mix('mbc,gbcak->gmak', BASE, mix('ab,kgc->gbcak', EPS[0], VEC)
                      + mix('gb,kac->gbcak', EPS[0], VEC))*Q(2)/3,
          mix('mbc,gbcak->gmak', BASE, mix('ac,kbg->gbcak', EPS[1], VEC)
                      + mix('gc,kba->gbcak', EPS[1], VEC))*Q(2)/3]
CURL1 = mix('nk,ml->mnkl', ONE, ONE) - mix('mn,kl->mnkl', ONE, ONE)        # d_k R_l in C^1_{mu nu}
CURL3 = EPS4                                                              # the same for C^3
PAIR = (mix('mad,nl->mnadl', VEC, ONE) - mix('nad,ml->mnadl', VEC, ONE)) / 2   # c = c'


def turn_current(spin):
    """s_{rho sigma}(J_{mu a}) = Sigma/2, the coefficient of J_{l b}."""
    return (mix('rsab,ml->rsmalb', spin, ONE) + mix('rm,sl,ab->rsmalb', ONE, ONE, TWO)
            - mix('sm,rl,ab->rsmalb', ONE, ONE, TWO)) / 2


def tensor_contact(spin):
    """c_{mu;rho sigma,a} from (18) of the note on coinciding points, the coefficient of J_{l b}."""
    rule = (mix('ms,rl,ab->mrsalb', ONE, ONE, TWO) - mix('rs,ml,ab->mrsalb', ONE, ONE, TWO)
            + mix('mrab,sl->mrsalb', spin, ONE) / 2 + mix('srab,ml->mrsalb', spin, ONE) / 2
            - mix('smab,rl->mrsalb', spin, ONE) / 2)
    return rule + turn_current(spin).transpose(2, 0, 1, 3, 4, 5)


TURN_J = [turn_current(s) for s in SPIN]
TURN_R = (mix('rm,sl->rsml', ONE, ONE) - mix('sm,rl->rsml', ONE, ONE)) / 2
WITH_T = [tensor_contact(s) for s in SPIN]
FLUX_T = [-(mix('mkab,nl->mnaklb', s, ONE) + mix('nkab,ml->mnaklb', s, ONE)) / 2 for s in SPIN]


def evenly(t):
    t = (t + t.transpose(0, 1, 3, 2, 4, 5)) / 2
    return (t + t.transpose(0, 1, 2, 3, 5, 4)) / 2


TURN_T = [evenly(mix('ra,sc,bd->rsabcd', ONE, ONE, ONE) - mix('sa,rc,bd->rsabcd', ONE, ONE, ONE)),
          evenly(mix('ra,sc,bd->rsabcd', ONE, ONE, ONE) + mix('sa,rc,bd->rsabcd', ONE, ONE, ONE)),
          mix('rs,ac,bd->rsabcd', ONE, ONE, ONE),
          evenly(mix('ab,rc,sd->rsabcd', ONE, ONE, ONE))]
TURN_T[2] = evenly(TURN_T[2])
TURN_T[3] = (TURN_T[3] + TURN_T[3].swapaxes(0, 1)) / 2
TENSOR = [TURN_T[0] + (TURN_T[2] - TURN_T[3]) / 2]              # s_{rho sigma}(Theta_{ab})




# Exact donor bytes and coefficient expansion; no execution of donor.
from ast import parse, literal_eval
from math import lcm
import hashlib
assert hashlib.sha1(b'blob %d\0'%len(source)+source).hexdigest()=='82ae13a7e521ce9ca34fec4b87de5ffbbdc65f8a'
tables={n.targets[0].id:literal_eval(n.value) for n in parse(source).body if hasattr(n,'targets') and len(n.targets)==1 and getattr(n.targets[0],'id',None) in ('SOURCE','MOVE','ETA')}
KIND=dict(J=(2,1), K=(1,2), R=(1,1), f=(0,0), g=(0,0), T=(2,2),e=(1,0),E=(0,1),
          p=(0,0),q=(0,0),F=(0,0),G=(0,0),c=(1,0),C=(0,1))
ODD=set('JKeEcC')
def rows(table):
    for item in table.replace('\n',' ').split(';'):
        head,tail=item.strip().split('|')
        yield head, {int(k):Fraction(v) for k,v in (z.split(':') for z in tail.split())}
@lru_cache(None)
def matchings(k):
    if k==0: return ((),)
    return tuple(((0,i),)+tuple((x+1,y+1) for x,y in a)+tuple((x+i+1,y+i+1) for x,y in b) for i in range(1,k,2) for a in matchings(i-1) for b in matchings(k-i-1))
@lru_cache(None)
def entries(k,m):
    pairs=matchings(k)[m]
    out=[]
    for choices in product((0,1),repeat=len(pairs)):
        a=[0]*k
        for (i,j),b in zip(pairs,choices): a[i],a[j]=b,1-b
        out.append((tuple(a),(-1)**sum(choices)))
    return out
def canonical(vars):
    s=1
    odd=[v for v in vars if v[0] in ODD]
    if len(set(odd))!=len(odd):return None,0
    for i in range(len(odd)):
        for j in range(i+1,len(odd)):
            if odd[i]>odd[j]:s=-s
    return tuple(sorted(vars)),s
def accumulate(poly,vars,coef):
    m,s=canonical(vars)
    if s:
        v=poly.get(m,0)+s*coef
        if v:poly[m]=v
        elif m in poly:del poly[m]
def split(word):
    fields=[(w[-1],len(w)-1) for w in word.split()]
    a=sum(KIND[f][0]+k for f,k in fields)
    b=sum(KIND[f][1]+k for f,k in fields)
    return fields,a,b
def makevars(fields,ia,ib):
    oa=ob=0;vs=[]
    for f,k in fields:
        u,d=KIND[f]
        jet=tuple(sorted(2*ia[oa+i]+ib[ob+i] for i in range(k)))
        vs.append((f,tuple(ia[oa+k:oa+k+u]),tuple(ib[ob+k:ob+k+d]),jet))
        oa+=u+k;ob+=d+k
    return vs
def coefficients(table, rule=False):
    den=lcm(*(v.denominator for h,r in rows(table) for v in r.values()))
    out=defaultdict(dict) if rule else {}
    for h,cs in rows(table):
        name,word=h.split('<') if rule else (None,h)
        fields,a,b=split(word)
        u,d=KIND[name] if rule else (0,0)
        for n,c in cs.items():
            ia_idx,ib_idx=divmod(n,len(matchings(b+d)))
            for ia,sa in entries(a+u,ia_idx):
                for ib,sb in entries(b+d,ib_idx):
                    coef=int(c*den)*sa*sb
                    if rule:
                        # Output indices are lowered with E2, [x,y] = (-1)^x delta(y,1-x).
                        aout=tuple(1-x for x in ia[a:]);bout=tuple(1-x for x in ib[b:])
                        coef*=(-1)**(sum(ia[a:])+sum(ib[b:]))
                        key=(name,aout,bout)
                        accumulate(out[key],makevars(fields,ia,ib),coef)
                    else: accumulate(out,makevars(fields,ia,ib),coef)
    return den,out
def derivvar(v,d): return v[:3]+(tuple(sorted(v[3]+(d,))),)
def derivative(poly,d):
    out={}
    for m,c in poly.items():
        for i,v in enumerate(m):accumulate(out,m[:i]+(derivvar(v,d),)+m[i+1:],c)
    return out

KIND.update(u=(1,0),U=(0,1),x=(1,1))
ODD.update('uU')
oldshape=dict(J=(4,2),K=(4,2),R=(4,),T=(4,4),e=(2,),E=(2,),u=(2,),U=(2,),x=(4,),f=(),g=())
def spinor(n,t):
 if n in 'JKeEuU':
  side=0 if n in 'Jeu' else 1
  if n in 'eEuU':return t@EPS[side]
  return mix('mb,mac,be->aec' if n=='J' else 'mb,mac,be->ace',t,VEC,EPS[side])
 if n in 'Rx':return mix('m,mac->ac',t,VEC)
 if n=='T':return mix('mn,mac,nbd->abcd',t,VEC,VEC)
 return t
def onehot(shape, idx):
 a=arr(shape);a[idx]=Q(1);return a
trans={}
for n,shape in oldshape.items():
 d=defaultdict(list)
 for idx in np.ndindex(shape):
  ts=spinor(n,onehot(shape,idx))
  for k in np.ndindex(ts.shape):
   if ts[k]:d[k].append((idx,ts[k]))
 trans[n]=d
def choices(v):
 n,up,dn,ds=v
 for idx,c in trans[n][up+dn]:
  derivchoices=[[(m,VEC[m,d//2,d%2]) for m in range(4) if VEC[m,d//2,d%2]] for d in ds]
  for dd in product(*derivchoices):
   vcoef=c
   for _,k in dd:vcoef*=k
   yield (n,idx,tuple(sorted(m for m,_ in dd))),vcoef
def accum(p,vars,c):
 m,s=canonical(vars)
 if s:
  v=p.get(m,Q(0))+c*s
  if v:p[m]=v
  elif m in p:del p[m]
def transform(name):
 scale,ps=coefficients(tables[name],True);out=defaultdict(dict)
 for (n,u,d),poly in ps.items():
  for mon,c in poly.items():
   for v in product(*(tuple(choices(x)) for x in mon)):
    z=Q(c)/scale
    for _,k in v:z*=k
    accum(out[n,u+d],[x for x,k in v],z)
 return out
S=transform('SOURCE');M=transform('MOVE');ETA_NEW=transform('ETA')
def numterms(p):return sum(len(d) for d in p.values())
print('New S terms in vector source basis',numterms(S),flush=True)
old=defaultdict(dict)
# old tensors as coefficient polynomials, then output into spinor coordinates
def emit(outn,ten,rule,outidx,variables,scale=Q(1)):
 for k in np.ndindex(ten.shape):
  if not ten[k]:continue
  m=dict(zip(rule,k))
  idx=tuple(m[x] for x in outidx)
  vs=[(n,tuple(m[x] for x in inds),tuple(m[x] for x in jets)) for n,inds,jets in variables]
  for spinidx in trans[outn]:
   for i,z in trans[outn][spinidx]:
    if i==idx:accum(old[outn,spinidx],vs,ten[k]*z*scale)
for side in (0,1):
 e='eE'[side];same='JK'[side];other='KJ'[side]
 # old one(s) sign reversed by the new checker
 t=VEC if side==0 else VEC.swapaxes(1,2)
 pair=PAIR.transpose(1,0,2,3,4) if side==0 else PAIR.transpose(0,1,3,2,4)
 curl=(2*side-1)*CURL1/2+ORIENT*CURL3/4
 # same current -> gf, differentiated epsilon or differentiated current
 for d1,d2 in (('k',''),('','k')):
  emit('gf'[side], FLUX_J[side], 'gmak','',[(e,'g',d1),(same,'ma',d2)],Q(-1))
 # opposite current -> tensor
 ten=mix('rab,mi->mriab',t,ONE) # axes m,r; old label i,b; eps a
 ten=(ten+ten.swapaxes(0,1))/2
 emit('T',ten,'mriab','mr',[(e,'a',''),(other,'ib','')])
 # opposite current -> R, total and separate marked derivative
 ten=mix('rab,mrkl->mabkl',t,curl)
 for d1,d2 in (('k',''),('','k')):
  emit('R',ten,'mabkl','l',[(e,'a',d1),(other,'mb',d2)],Q(-1))
 emit('R',pair,'nmabl','l',[(e,'a','n'),(other,'mb','')])
 emit(same,FLUX_R[side],'malb','lb',[(e,'a',''),('R','m','')],Q(-1))
 emit(other,LAMBDA[1-side],'alb','lb',[(e,'a',''),('fg'[side],'','')],Q(-1))
# Compare all one-label monomials; free derivative term separate.
def filtered(p,n):
 return {k:{m:c for m,c in d.items() if len(m)==n} for k,d in p.items() if any(len(m)==n for m in d)}
def diff(p,q):
 result={}
 for k in p.keys()|q.keys():
  d={m:p.get(k,{}).get(m,Q(0))-q.get(k,{}).get(m,Q(0)) for m in p.get(k,{}).keys()|q.get(k,{}).keys()}
  d={m:c for m,c in d.items() if c}
  if d:result[k]=d
 return result
d=diff(filtered(S,2),filtered(old,2))
print('one-label differential residual',numterms(d),list(d.items())[:1],flush=True)
assert not d

def edge(sign, flux):
    """The coefficient of -d_nu in (sign C^1/2 + C^3/4)_{l r}, with R replaced by flux."""
    return (sign * (mix('nr,l...->lrn...', ONE, flux) - mix('lr,n...->lrn...', ONE, flux)) / 2
            + ORIENT * mix('lrns,s...->lrn...', EPS4, flux) / 4)


def closed_equal(side):
    """X of the current with two currents of the other kind, indices d; n b; l a; J_{mB}."""
    t = VEC if side == 1 else VEC.swapaxes(1, 2)                # t[r, index of the pair, index of eps]
    own = 1 - side
    inner = WITH_T[own].transpose(0, 1, 2, 3, 4, 5) + edge(2 * side - 1, FLUX_R[own]).transpose(
        2, 0, 1, 3, 4, 5)                                       # n l r b m B
    return A * (mix('rad,nlrbmB->dnblamB', t, inner) - mix('rbd,nrlamB->dnblamB', t, TURN_J[own]))


def closed_mixed(side):
    """X of the current with (same, other), indices a; n b; l d; J_{mB} of the same kind."""
    t = VEC if side == 0 else VEC.swapaxes(1, 2)
    pair = PAIR if side == 0 else PAIR.transpose(1, 0, 3, 2, 4)
    contact = WITH_T[side].transpose(1, 2, 0, 3, 4, 5)          # l r n b m B
    flux = FLUX_T[side].transpose(0, 1, 3, 2, 4, 5)             # l r n b m B
    half = edge(2 * side - 1, FLUX_R[side])                     # l r n a m B
    if side == 0:
        shifted = mix('lnbds,samB->anbldmB', pair, FLUX_R[0])
    else:
        shifted = mix('nlbds,samB->anbldmB', PAIR.transpose(0, 1, 3, 2, 4), FLUX_R[1])
    return A * (mix('rad,lrnbmB->anbldmB', t, contact - flux)
                - mix('rbd,lrnamB->anbldmB', t, flux + half) + shifted
                + mix('lad,nm,bB->anbldmB', t, ONE, TWO) / 4 + mix('lbd,nm,aB->anbldmB', t, ONE, TWO) / 4)




# old closed forms for two labels; no momentum, one odd source of each mark.
old2=old;old=defaultdict(dict)
for side in (0,1):
 e='eE'[side];same='JK'[side];other='KJ'[side]
 # both other: polarized C antisymmetric, hence quadratic polynomial is half.
 emit(other,closed_equal(side),'dnblamB','mB',[(e,'d',''),(other,'nb',''),(other,'la','')],Q(1)/2)
 emit(same,closed_mixed(side),'anbldmB','mB',[(e,'a',''),(same,'nb',''),(other,'ld','')])
 # R contact with current of opposite chirality; source order fixed e,current,R.
 t=VEC if side==0 else VEC.swapaxes(1,2)
 # want = -t_ns R_n /3 + t_sl R_l /2 + t_nn R_s /3
 #       -(1-2 side) t_nr R_l eps4_nlsr /6
 ten=arr((2,4,2,4,4))
 for a,n,b,l,s in product(range(2),range(4),range(2),range(4),range(4)):
  ten[a,n,b,l,s] = (-t[s,a,b]*ONE[n,l]/3+t[l,a,b]*ONE[n,s]/2+t[n,a,b]*ONE[l,s]/3
                   -(1-2*side)*sum(t[r,a,b]*EPS4[n,l,s,r] for r in range(4))/6)
 emit('R',ten,'anbls','s',[(e,'a',''),(other,'nb',''),('R','l','')])
 # scalar of same chirality contact only
 ten=mix('ab,sn->anbs',EPS[side],ONE)*Q(3)/4+mix('nsac,cb->anbs',SPIN[side],EPS[side])/2
 emit('R',ten,'anbs','s',[(e,'a',''),(same,'nb',''),('fg'[side],'','')],Q(1-2*side))
d=diff(filtered(S,3),filtered(old,3))
print('two-label residual',numterms(d),list(d.items())[:1],flush=True)
assert not d


old=defaultdict(dict)
for side in (0,1):
 e='eE'[side];same='JK'[side]
 t=arr((4,2,4,2))
 for m,a in product(range(4),range(2)):t[m,a,m,a]=Q(1)
 emit(same,t,'makb','ma',[(e,'b','k')])
d=diff(filtered(S,1),filtered(old,1))
assert not d
print('free d-epsilon source shift residual',numterms(d))


old=defaultdict(dict)
for n in 'Rfg':
 shape=oldshape[n]
 if n=='R':
  ten=mix('nk,ml->nkml',ONE,ONE)
  for d1,d2 in (('k',''),('','k')):
   emit(n,ten,'nkml','l',[('x','n',d1),(n,'m',d2)],Q(-1))
  emit(n,TURN_R,'rsml','l',[('x','s','r'),(n,'m','')])
 else:
  for d1,d2 in (('k',''),('','k')):
   emit(n,ONE,'nk','',[('x','n',d1),(n,'',d2)],Q(-1))
d=diff(filtered(M,2),{k:{m:-c for m,c in p.items()} for k,p in old.items()})
assert not d
print('MOVE Rfg equals minus old shift (exact)')
old=defaultdict(dict)
ten=mix('mk,ns->mnks',ONE,ONE)
ten=(ten+ten.swapaxes(0,1))/2
emit('T',ten,'mnks','mn',[('x','s','k')])
d=diff(filtered(M,1),filtered(old,1))
assert not d
print('MOVE tensor source equals old wedge (exact)')


# exact ETA relative to old bracket conventions
old=defaultdict(dict)
# vector generated by mixed pair; old vector has e2 before e1, sign - in e,U order
emit('x',VEC,'rad','r',[('e','a',''),('U','d','')],Q(-1))
d=diff(filtered(ETA_NEW,2),{k:{m:-c for m,c in p.items()} for k,p in old.items()})
assert not d
print('ETA vector equals minus old vector (exact)')
old=defaultdict(dict)
for n in 'JK':
 side='JK'.index(n);outn='eE'[side]
 ten=mix('mad,bB->admbB',VEC,TWO)/2
 # second term for J: VEC[m,b,d]*delta[a,B]; for K: VEC[m,a,b]*delta[d,B]
 if n=='J':ten=ten+mix('mbd,aB->admbB',VEC,TWO)/4
 else:ten=ten+mix('mab,dB->admbB',VEC,TWO)/4
 emit(outn,ten,'admbB','B',[('e','a',''),('U','d',''),(n,'mb','')])
for side in (0,1):
 e='eE'[side];u='uU'[side];other='KJ'[side]
 t=VEC if side==0 else VEC.swapaxes(1,2)
 ten=-(mix('mad,bB->abmdB',t,TWO)+mix('mbd,aB->abmdB',t,TWO))/4
 emit(e,ten,'abmdB','B',[(e,'a',''),(u,'b',''),(other,'md','')])
d=diff(filtered(ETA_NEW,3),filtered(old,3))
assert not d
print('ETA field-dependent parameters equal old remainder (exact)')

# Mutation controls: fix absolute coefficients rather than just comparing
# two jointly mutated implementations. SOURCE, MOVE and ETA polynomials
# before mutation are compared to the unchanged predecessor-derived tensors.
for name, token, mutant, p in (
 ('SOURCE','J<de|0:-1','J<de|0:1',S),
 ('SOURCE','J<e J K|0:5/6','J<e J K|0:-5/6',S),
 ('MOVE','f<x df|0:1/2','f<x df|0:-1/2',M),
 ('ETA','x<e U|0:-2','x<e U|0:2',ETA_NEW)):
 original=tables[name]
 assert original.count(token)==1
 tables[name]=original.replace(token, mutant, 1)
 assert diff(transform(name),p)
 tables[name]=original
 print('MUTANT REJECTED',name,token)
print('PASS exact free/one/two contact correspondence and MOVE/ETA conventions')


from functools import lru_cache
ZERO=(0,)*4
basis=[tuple(int(i==j) for i in range(4)) for j in range(4)]
def plus(p,k):return tuple(i+j for i,j in zip(p,k))
def mv(p):return qarray(p)
def audit_third(side):
 e='eE'[side];same='JK'[side];other='KJ'[side]
 t=VEC if side==0 else VEC.swapaxes(1,2)
 pair=PAIR.transpose(1,0,2,3,4) if side==0 else PAIR.transpose(0,1,3,2,4)
 curl=(2*side-1)*CURL1/2+ORIENT*CURL3/4
 L=mix('rab,mrkl->ambkl',t,curl) # param a, current m,b, derivative k, output l
 P=L-pair.transpose(2,1,3,0,4)
 def A_R(p,l):return mix('ambkr,k->ambr',P,mv(p))+mix('ambkr,k->ambr',L,mv(l))
 # T_old = -sym t weighted by the vector component of current.
 TT=-mix('rab,mi->aibmr',t,ONE)
 TT=(TT+TT.swapaxes(3,4))/2
 Rcontact=arr((2,4,2,4,4))
 for a,n,b,l,s in product(range(2),range(4),range(2),range(4),range(4)):
  Rcontact[a,n,b,l,s]= -(-t[s,a,b]*ONE[n,l]/3+t[l,a,b]*ONE[n,s]/2+t[n,a,b]*ONE[l,s]/3
                   -(1-2*side)*sum(t[r,a,b]*EPS4[n,l,s,r] for r in range(4))/6)
 # closed_equal polarized old two(other,other) coefficient -closed_equal
 CC=-closed_equal(side) # d ; n b ; l a ; m B
 # exact old bracket_t output R only, with free indices a,s,i,b,r
 @lru_cache(None)
 def B_R(p,k,l):
  K=mv(k);PL=mv(plus(k,plus(p,l))); KL=mv(plus(k,l))
  Rmove=-mix('s,mr->smr',PL,ONE)+mix('k,ksmr->smr',K,TURN_R)
  Jmove=-mix('s,ij,bc->sibjc',KL,ONE,TWO)+mix('k,ksibjc->sibjc',K,TURN_J[1-side])
  et= mix('s,ac->asc',mv(p),TWO)-mix('k,ksac->asc',K,SPIN[side])/2
  return (mix('smr,aibm->asibr',Rmove,A_R(p,l))-mix('sibjc,ajcr->asibr',Jmove,A_R(p,plus(k,l)))+
          mix('asc,cibr->asibr',et,A_R(plus(p,k),l)))
 @lru_cache(None)
 def W_R(p,k,l):
  # coefficient of h[n,s]; use exact predecessor with_tensor difference formula
  ans=arr((2,4,2,4,4,4)) # a,i,b,n,s,r
  for n in range(4):
   at=B_R(ZERO,basis[n],ZERO)
   cross=B_R(p,basis[n],l)-at-B_R(p,ZERO,l)
   polar=B_R(ZERO,plus(k,basis[n]),ZERO)-B_R(ZERO,k,ZERO)-at
   ans[:,:,:,n,:,:]-=(cross+polar).transpose(0,2,3,1,4)
   for r in range(n,4):
    pol=at if n==r else B_R(ZERO,plus(basis[n],basis[r]),ZERO)-at-B_R(ZERO,basis[r],ZERO)
    ans[:,:,:,n,r,:]+=mix('asibr,s->aibr',pol,mv(k))
  return ans
 # eta_old coefficient at zero parameter momenta from check_one:
 eta=-(mix('iad,bD->abidD',t,TWO)+mix('ibd,aD->abidD',t,TWO))/4
 for n,K in enumerate(basis):
  # First order in bracket_two: (ea,p=0) then (eb,k)
  W1=W_R(K,ZERO,ZERO)
  order1=(-mix('aibmn,djcmnr->adibjcr',TT,W1)+mix('ajcmn,dibmnr->adibjcr',TT,W1)
         -mix('aibjcqD,dqDr->adibjcr',CC,A_R(K,ZERO)))
  # Reverse order, including R part from first contraction on p=k.
  W2=W_R(ZERO,K,ZERO)
  order2=(mix('dibmn,ajcmnr->adibjcr',TT,W2)-mix('djcmn,aibmnr->adibjcr',TT,W2)
         +mix('dibm,ajcmr->adibjcr',A_R(K,ZERO),Rcontact)-mix('djcm,aibmr->adibjcr',A_R(K,ZERO),Rcontact)
         +mix('dibjcqD,aqDr->adibjcr',CC,A_R(ZERO,K)))
  rem=(mix('adibD,Djcr->adibjcr',eta,A_R(K,ZERO))-mix('adjcD,Dibr->adibjcr',eta,A_R(K,ZERO)))
  tensor=order1-order2+rem
  # own label corresponds to the second parameter eb replaced by its n-th vector component.
  # Other labels repeated: convert polarized coefficient to polynomial by factor 1/2.
  # emit manual with own component (n,d)
  for a,d,i,b,j,c,r in np.ndindex(tensor.shape):
   val=tensor[a,d,i,b,j,c,r]
   if val:
    vs=[(e,(a,),()),(same,(n,d),()),(other,(i,b),()),(other,(j,c),())]
    for outidx,co in trans['R'].items():
     for idx,z in co:
      if idx==(r,):accum(old['R',outidx],vs,val*z/2)
  print('third side',side,'n',n,'terms',numterms(old),flush=True)
old=defaultdict(dict)
for side in (0,1):audit_third(side)
d=diff(filtered(S,4),filtered(old,4))
print('third residual',numterms(d),list(d.items())[:1] if numterms(d)<10 else list(d.items())[0][0],flush=True)
assert not d

oldsource=tables['SOURCE']
token='R<e J K K|0:1/3'
assert oldsource.count(token)==1
tables['SOURCE']=oldsource.replace(token,'R<e J K K|0:-1/3',1)
assert diff(filtered(transform('SOURCE'),4),filtered(old,4))
tables['SOURCE']=oldsource
print('MUTANT REJECTED third-current R coefficient')
print('PASS all SOURCE h=0 coefficients plus MOVE/ETA conventions, exact Q(i); no analytic claim or full omitted-Theta commutator')

# Exact source bracket on one bilinear: same scope as old numerical check_operator.
def scaled(table):
 den,p=coefficients(table,True)
 return {k:{m:Fraction(c,den) for m,c in d.items()} for k,d in p.items()}
S1=scaled(tables['SOURCE'])
SS2={}
for k,d in S1.items():
 p={}
 for m,c in d.items():
  accumulate(p,tuple((('u' if v[0]=='e' else 'U' if v[0]=='E' else v[0]),)+v[1:] for v in m),c)
 SS2[k]=p
EPS_CLOSE=scaled(tables['ETA'])
MOVE_RULE=scaled(tables['MOVE'])
def jet_rule(rule,v):
 p=rule.get(v[:3],{})
 for j in v[3]:p=derivative(p,j)
 return p
def act(rule,poly,allowed):
 out={}
 for m,c in poly.items():
  for i,v in enumerate(m):
   if v[0] not in allowed:continue
   for n,z in jet_rule(rule,v).items():
    accumulate(out,m[:i]+n+m[i+1:],c*z)
 return out
def combine(a,b,f=1):
 p=a.copy()
 for m,c in b.items():
  x=p.get(m,0)+f*c
  if x:p[m]=x
  elif m in p:del p[m]
 return p
def allowedpair(m):
 p=tuple(sorted(v[0] for v in m if v[0] in 'eEuU'))
 return p in (('e','u'),('U','e'),('E','U')) # E comes before U
nres=nleft=nright=0
for k in S1.keys():
 if k[0] not in 'Rfg':continue
 left=combine(act(S1,SS2[k],'JKRfgT'),act(SS2,S1[k],'JKRfgT'),-1)
 right=combine(act(EPS_CLOSE,S1[k],'eE'),act(EPS_CLOSE,MOVE_RULE.get(k,{}),'x'),-1)
 def one(p):return {m:c for m,c in p.items() if allowedpair(m) and sum(v[0] in 'JKRfgT' for v in m)==1}
 nleft+=len(one(left)); nright+=len(one(right))
 d=combine(one(left),one(right),-1)
 nres+=len(d)
 if d:print(k, list(d.items())[:3])
print('exact one-bilinear source commutator left/right terms',nleft,nright,'residual',nres)
assert nres==0
