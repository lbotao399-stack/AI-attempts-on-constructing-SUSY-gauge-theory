from fractions import Fraction as F
from itertools import product
def f(s):return F(s)
def iv(x):
 a,b=map(f,x)
 if a>b:raise ValueError('invalid interval')
 return a,b
def sign(x):return 1 if x[0]>0 else -1 if x[1]<0 else 0
def det_corner(a,b,c,d):
 values=[x*y-z*w for x,y,z,w in product(a,b,c,d)]
 return min(values),max(values)
def times(a,b):
 x=[i*j for i in a for j in b]
 return min(x),max(x)
def det_prod(a,b,c,d):
 x,y=times(a,b),times(c,d)
 return x[0]-y[1],x[1]-y[0]
def stop(ep,grid,Ld,Lz):
 def fail(x):return ('FAIL',x)
 if len(ep)!=2:return fail('need distinct predeclared endpoints')
 names=['z','chi0','chi1','t0','t1','s0','s1']
 m=tuple(f(x['m']) for x in ep)
 if m[0]>=m[1]:return fail('endpoint order')
 signs=[]; dz=[]
 for k,e in enumerate(ep):
  z,c0,c1,t0,t1,s0,s1=[iv(e[x]) for x in names]
  vals=[]
  for v in ((c0,t1,c1,t0),(s1,t0,s0,t1)):
   left=det_corner(*v);right=det_prod(*v)
   if left!=right:return fail('independent determinant checks disagree')
   vals.append(left)
  den,num=vals
  if not sign(z):return fail('endpoint sign normalization meets zero')
  if not sign(den):return fail('endpoint fitting denominator meets zero')
  if not sign(num):return fail('endpoint numerator sign unresolved')
  signs.append(sign(num));dz.append((den,z))
 if signs[0]==signs[1]:return fail('same-sign numerators')
 if len(grid)<2:return fail('whole-bracket denominator witness missing')
 points=[f(r['m']) for r in grid]
 if points[0]!=m[0] or points[-1]!=m[1] or any(a>=b for a,b in zip(points,points[1:])):return fail('whole-bracket grid mismatch')
 for ix,(name,lipschitz) in enumerate((('d',f(Ld)),('z',f(Lz)))):
  boxes=[iv(r[name]) for r in grid]
  s=sign(boxes[0])
  if lipschitz<0 or not s or any(sign(x)!=s for x in boxes):return fail('whole-bracket '+name+' signs unverified')
  if any(max(a[0],b[0])>min(a[1],b[1]) for a,b in zip((boxes[0],boxes[-1]),(dz[0][ix],dz[1][ix]))):return fail('grid and endpoint '+name+' inconsistent')
  margin=lambda x:x[0] if s>0 else -x[1]
  if any(min(margin(a),margin(b))<=lipschitz*(y-x)/2 for a,b,x,y in zip(boxes,boxes[1:],points,points[1:])):return fail('whole-bracket '+name+' floor unresolved')
 return ('AUDITABLE_FINITE_BRACKET','continuous numerator and both denominators assumed/externally verified on same-law input')
if __name__=='__main__':
 I=lambda x:(x,x)
 base={a:I(v) for a,v in zip(['z','chi0','chi1','t0','t1','s0','s1'],['1/2','1/2','0','1/2','1/2','0','1/2'])}
 a=dict(base,m='-7/8'); b=dict(base,m='-3/4',s1=I('-1/2'))
 grid=[dict(m=m,d=I('1/4'),z=I('1/2')) for m in ('-7/8','-3/4')]
 cases=[([a,b],grid,'1','1'),([a,dict(b,s1=('-1/2','1/2'))],grid,'1','1'),([a,dict(b,t1=('-1/4','1/2'))],grid,'1','1'),([a,b],grid,'4','1'),([a,b],grid,'1','8'),([a,dict(b,z=('-1/8','1/8'))],grid,'1','1'),([a,b],[],'0','0')]
 out=[stop(*x) for x in cases]
 assert out[0][0]=='AUDITABLE_FINITE_BRACKET' and all(x[0]=='FAIL' for x in out[1:])
 for x in out: print(*x,sep=': ')
