from native48_rational_gram_api import *
def read(v):return {a:[str(x) for x in b] for a,b in v.items()}
z=[0]*4
A=[[7,0,0,0],z,z]
def B(s):return [[s,0,0,0],[0,s,0,0],[-s,0,0,0]]
p,n=[compute(1,A,B(s),-1) for s in (7,-7)]
assert Q(744,1000)<p['Yss'][0]<=p['Yss'][1]<Q(745,1000)
assert Q(-542,1000)<n['Yss'][0]<=n['Yss'][1]<Q(-541,1000)
assert p['Yssk'][0]>0>n['Yssk'][1]
u=compute('1/1000000',A,[[0,0,7,0],[0,0,0,7],[0,0,-7,0]],-1)
assert u['Yssk'][0]<0<u['Yssk'][1] # interval engine cannot classify this structural-zero rotation
bare=compute(1,[z]*3,[z]*3,-1)
assert bare['H'][0]>1 and bare['Ys']==(0,0)
h0=compute(0,A,B(7),-1)
assert h0['H']==(1,1) and all(v==(0,0) for a,v in h0.items() if a!='H')
g=covariance_inputs({a:(0,0) for a in ('Ys','Yss','Yk','Ysk','Yssk')},[p,n]); assert set(g)=={'T','Tk','R','TR'}
r=response('1/1000000',{a:(-1,1) for a in ('T','Tk','R','TR')}); assert r['sign']=='unknown'
try:compute(1,[[8,0,0,0],z,z],B(7),-1)
except ValueError:pass
else:raise AssertionError('out of compact')
try:response(1,{'Tk':(1,2)})
except ValueError:pass
else:raise AssertionError('missing joint moments')
print(json.dumps({'eight_checks':'pass','k1_aligned_Yss':[float(x) for x in p['Yss']],'k1_anti_Yss':[float(x) for x in n['Yss']], 'k1_aligned_Yssk':[float(x) for x in p['Yssk']], 'k1_anti_Yssk':[float(x) for x in n['Yssk']], 'near_zero_local_Yssk':[float(x) for x in u['Yssk']], 'near_zero_joint_response':r['sign']},indent=2))
