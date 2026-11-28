"""Strict same-tape numerical certificate for fixed q,s E07 remainder and lower terms."""
import sys
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
def sha(p):return sha256(p.read_bytes()).hexdigest()
args=sys.argv[1:]
p=Path('fifth-spin2-high95-loU-pressure.py')
assert sha(p)=='8f2ce90fb26f43cd831f31d8bc5649f2acf51544babf7dcc7ce5bdfd8ec9cec1'
code=p.read_text()
exec(compile(code[:code.index('out={}')]+code[code.index('def exact_interval'):code.index('for i,j in keys:')],str(p),'exec'),globals())
pp=Path('fifth-spin2-high95-loU-receiver.json')
assert sha(pp)=='1f8c03b6488eb6c03da52f33cc8cb3aa1306d06f182d0d0945b20d1cb92ffb5a'
rec=json.loads(pp.read_text());nodes=list(map(lambda z:list(map(F,z)),rec['disk_nodes']))
W2=[list(map(F,z))for z in rec['weights']]
basis=keys;mat=[[a**i*b**k for a,b in nodes]+[F(int(l==r))for r in range(16)]for l,(i,k) in enumerate(basis)]
for i in range(16):
 r=next(l for l in range(i,16)if mat[l][i]);mat[i],mat[r]=mat[r],mat[i]
 t=mat[i][i];mat[i]=[v/t for v in mat[i]]
 for l in range(16):
  if l!=i:
   t=mat[l][i];mat[l]=[a-t*b for a,b in zip(mat[l],mat[i])]
def add(a,b):return [a[0]+b[0],a[1]+b[1]]
def mulint(a,b):
 t=[i*j for i in a for j in b];return [min(t),max(t)]
def scal(a,c):return mulint(a,[c,c])
def exact_weights(vals):
 return [sumint(scal(w,k)for w,k in zip(vals,m[16:]))for m in mat]
def sumint(xs):
 z=[F(0),F(0)]
 for x in xs:z=add(z,x)
 return z
W0=exact_weights([list(map(F,exact_interval(m(i,j)/Z)))for i,j in basis])
W1=exact_weights([list(map(F,exact_interval((v(F(42854566881918351,45106363340161649))*m(i+1,j)+v(F(14073738349772800,45106363340161649))*m(i,j+1))/Z)))for i,j in basis])
data={};shards={}
for path in map(Path,args):
 A=[json.loads(z)for z in path.read_text().splitlines()]
 j=A.pop();a,b=j['first'],j['last']
 assert j['status']=='NATIVE_ACTUAL_CONDITIONAL_W_RAW_Q' and j['control'] and j['shared_rh_bases']==936 and j['geometries']==(b-a)*936
 assert [z['row']for z in A]==list(range(a,b)) and not(set(data)&set(range(a,b)))
 for row in A:
  k=row['row'];l,h=map(F,row['exact']);assert l<=h and row['inv_defect']<1/20 and row['det_defect']<2**-18
  data[k]=[l,h]
 shards[path.name]={'sha':sha(path),'sec':j['seconds']}
assert sorted(data)==list(range(112))
R=[scal(sumint(data[i*7+k]for k in range(7)),F(1,7))for i in range(16)]
term=[sumint(mulint(w,z)for w,z in zip(W,R))for W in (W0,W1,W2)]
low=add(scal(term[0],coeff[0]),scal(term[1],coeff[1]))
full=add(low,term[2])
def enc(a):return {'exact':list(map(str,a)),'display':list(map(float,a))}
print(json.dumps(dict(status='ORIGINAL_FIXED_QS_CONDITIONAL_ACTUAL_RAW_NATIVE_REMAINDER',rows=112,actual_geometries=112*936,independent_direct60_comparisons=36,
 M0=enc(term[0]),M1=enc(term[1]),cut_weighted_low=enc(low),cut_remaining=enc(term[2]),complete_degree60=enc(full),disk_cofactor_averages=list(map(enc,R)),
 weight_L1_upper=[float(sum(max(abs(z[0]),abs(z[1]))for z in W))for W in (W0,W1,W2)],
 strict_scope='fixed genuine q,s and exact dominant h radius; complete r, all w and projected h directions; no outer integration',shards=shards)))
