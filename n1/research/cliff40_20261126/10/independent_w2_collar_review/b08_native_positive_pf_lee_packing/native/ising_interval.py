from dataclasses import dataclass
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
from fractions import Fraction

@dataclass(frozen=True)
class IV:
 lo: Decimal
 hi: Decimal
 def __post_init__(self):
  if not self.lo.is_finite() or not self.hi.is_finite() or self.lo>self.hi:
   raise ValueError('unordered or nonfinite interval')
 def contains_zero(self): return self.lo<=0<=self.hi
 def wire(self): return [str(self.lo),str(self.hi)]

class Directed:
 def __init__(self, precision=72):
  if not 32<=precision<=400: raise ValueError('precision bounds')
  self.d,self.u,self.n=(Context(prec=precision,rounding=r,Emax=999999999,Emin=-999999999)
                      for r in (ROUND_FLOOR,ROUND_CEILING,ROUND_HALF_EVEN))
  self.zero=IV(Decimal(0),Decimal(0)); self.one=IV(Decimal(1),Decimal(1))
 def point(self,x):
  if type(x) is float: raise TypeError('binary float is not a literal')
  if isinstance(x,Fraction):
   a,b=Decimal(x.numerator),Decimal(x.denominator)
   return IV(self.d.divide(a,b),self.u.divide(a,b))
  x=Decimal(x)
  return IV(x,x)
 def interval(self,x):
  if isinstance(x,IV): return x
  if isinstance(x,(list,tuple)) and len(x)==2:
   lo,hi=self.point(x[0]),self.point(x[1])
   return IV(lo.lo,hi.hi)
  return self.point(x)
 def add(self,a,b): return IV(self.d.add(a.lo,b.lo),self.u.add(a.hi,b.hi))
 def neg(self,a): return IV(a.hi.copy_negate(),a.lo.copy_negate())
 def sub(self,a,b): return self.add(a,self.neg(b))
 def mul(self,a,b):
  pairs=[(x,y) for x in (a.lo,a.hi) for y in (b.lo,b.hi)]
  return IV(min(self.d.multiply(x,y) for x,y in pairs),max(self.u.multiply(x,y) for x,y in pairs))
 def div(self,a,b):
  if b.contains_zero(): raise ValueError('normalizer interval touches zero')
  return self.mul(a,IV(self.d.divide(Decimal(1),b.hi),self.u.divide(Decimal(1),b.lo)))
 def exp(self,x):
  # Decimal Context.exp specifies correct ROUND_HALF_EVEN; outward neighbor is explicit.
  l=self.n.exp(x.lo);u=self.n.exp(x.hi)
  return IV(max(Decimal(0),self.n.next_minus(l)),self.n.next_plus(u))
 def sum(self,seq):
  v=self.zero
  for x in seq:v=self.add(v,x)
  return v

def word(indices,N,max_degree):
 keys=list(indices)
 if any(type(j) is not int or j<0 or j>=N for j in keys):
  raise ValueError('invalid native center time')
 ks=tuple(sorted(j for j in set(keys) if keys.count(j)%2))
 if len(ks)>max_degree: raise ValueError('off-model monomial degree')
 return ks

class Orbit:
 def __init__(self,H,J,beta,precision=72,K=None):
  self.I=D=Directed(precision)
  self.N=len(H)
  if self.N<3 or len(J)!=self.N: raise ValueError('invalid periodic roster')
  H,J=([D.interval(x) for x in xs] for xs in (H,J));self.beta=D.interval(beta)
  if self.beta.lo<0: raise ValueError('negative bare coupling')
  self.raw_H=H;self.raw_J=J
  self.shift=[]; self.T=[]
  for h,j in zip(H,J):
   vals=[[D.mul(self.beta,D.add(D.mul(h,D.point(s)),D.mul(j,D.point(s*t))))
          for t in (1,-1)] for s in (1,-1)]
   anchor=max(x.hi for a in vals for x in a)
   self.shift.append(anchor)
   self.T.append([[D.exp(D.sub(x,D.point(anchor))) for x in row] for row in vals])
  self.K=None if K is None else D.interval(K)
  self.cache={}
 def z(self,S=(),pins=()):
  D=self.I; one=D.one;zero=D.zero
  S=word(S,self.N,4);pin=dict(pins)
  if len(pin)!=len(pins) or any(type(j) is not int or j<0 or j>=self.N or type(v) is not int or v not in (1,-1) for j,v in pins):
   raise ValueError('invalid fixed-pattern constraint')
  key=(S,tuple(sorted(pins)))
  if key in self.cache:return self.cache[key]
  M=[[one,zero],[zero,one]]
  for j,A in enumerate(self.T):
   k=[[zero,zero] if j in pin and pin[j]!=(1,-1)[i] else
       [D.neg(x) if j in S and i==1 else x for x in row] for i,row in enumerate(A)]
   M=[[D.add(D.mul(M[a][0],k[0][b]),D.mul(M[a][1],k[1][b])) for b in range(2)] for a in range(2)]
  v=D.add(M[0][0],M[1][1]);self.cache[key]=v
  return v
 def normalizer(self,sectors=None):
  if sectors is None:return self.z()
  if (not sectors or any(len(s)!=self.N or tuple(sorted(j for j,_ in s))!=tuple(range(self.N)) for s in sectors)
      or len({tuple(sorted(s)) for s in sectors})!=len(sectors)):
   raise ValueError('sectors must be unique complete patterns')
  return self.I.sum(self.z(pins=s) for s in sectors)
 def moment(self,S,sectors=None):
  Z=self.normalizer(sectors)
  term=self.z(S) if sectors is None else self.I.sum(self.z(S,pins=s) for s in sectors)
  return self.I.div(term,Z)
 def polynomial(self,terms,sectors=None):
  D=self.I
  return D.sum(D.mul(D.interval(coef),self.moment(S,sectors)) for S,coef in terms)
 def payload(self,rows,representation,sectors=None,pf=None):
  if representation not in ('conditional_marks','pf_times_normalized','undivided_cofactors'):
   raise ValueError('explicit raw representation required')
  if pf is None and representation=='pf_times_normalized':
   raise ValueError('Pf interval required for pf_times_normalized')
  if pf is not None and representation=='conditional_marks':
   raise ValueError('conditional_marks would mix source semantics; use explicit raw mode')
  D=self.I;z=self.normalizer(sectors)
  if z.lo<=0: raise ValueError('strictly positive gauge normalizer unavailable')
  vals={k:self.polynomial(terms,sectors) for k,terms in rows.items()}
  q=None if pf is None else D.interval(pf)
  if representation=='pf_times_normalized':
   if q.contains_zero(): raise ValueError('Pf-normalized mode unavailable when sign or nonzero is unresolved; use undivided cofactors')
   vals={k:D.mul(q,v) for k,v in vals.items()}
  # For full orbit averaged under Haar group divide by 2^N using denominator symbol.
  shift=D.sum(D.point(x) for x in self.shift)
  if self.K is not None: shift=D.sub(shift,D.mul(self.beta,self.K))
  return dict(representation=representation,gauge_scaled_Z=z.wire(),
   common_exp_factor_exponent=shift.wire(),full_Haar_group_count=2**self.N,
   values={k:x.wire() for k,x in vals.items()},
   scaled_weighted_mark_numerators={k:D.mul(z,x).wire() for k,x in vals.items()},
   scaled_signed_partition=None if q is None else D.mul(z,q).wire())
 def verify_energy(self,pins,energy):
  if self.K is None: raise ValueError('physical action validation requires K')
  states=dict(pins)
  if len(pins)!=self.N or set(states)!=set(range(self.N)) or any(type(x) is not int or x not in (1,-1) for x in states.values()):
   raise ValueError('energy validation requires complete center pattern')
  D=self.I
  vals=[]
  for j,(h,k) in enumerate(zip(self.raw_H,self.raw_J)):
   vals.append(D.mul(h,D.point(states[j])))
   vals.append(D.mul(k,D.point(states[j]*states[(j+1)%self.N])))
  pred=D.sub(self.K,D.sum(vals));obs=D.interval(energy)
  if pred.lo>obs.hi or obs.lo>pred.hi:
   raise ValueError('off-model literal action, H/J fail pinned native energy')
  return pred
