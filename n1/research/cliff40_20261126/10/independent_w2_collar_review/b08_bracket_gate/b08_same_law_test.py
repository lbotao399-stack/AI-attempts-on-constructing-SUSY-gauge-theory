import copy, json,hashlib
from b08_same_law_gate import *
I=lambda s:[s,s]
base={a:I(v) for a,v in zip(['z']+CHANNEL,['1/2','1/2','0','1/2','1/2','0','1/2'])}
lo,hi='-7/8','-3/4'
law=dict(measure='original-bounded-ward-signed',source_commit='e0e4f72639e84002fb0f0be4a149721ce29d8c09',envelope_sha='1'*64,sampler_sha='2'*64,protocol_sha='3'*64,normalization='one-fixed-envelope-over-mass-bracket',probe='full',channel_order=CHANNEL,range=[lo,hi])
lid=digest(law)
g=[dict(m=m,d=I('1/4'),z=I('1/2')) for m in [lo,hi]]
def item(kind,id,body):return dict(kind=kind,id=id*64,law=lid,body=body)
b=dict(law=law,protocol=item('protocol_pass','a',dict(status='RETAINED_PROTOCOL_VERIFIED',protocol_sha=law['protocol_sha'],source_commit=law['source_commit'])),endpoints=item('endpoints_simultaneous','b',dict(intervals=[dict(base,m=lo),dict(base,m=hi,s1=I('-1/2'))],envelope_sha=law['envelope_sha'],channel_order=CHANNEL,simultaneous_method='predeclared-bonferroni')),bracket=item('bracket_derivative','c',dict(grid=g,Ld='1',Lz='1',envelope_sha=law['envelope_sha'],normalization=law['normalization'],d_convention='chi0*t1-chi1*t0',z_convention='E[P_m/W]',range=[lo,hi],method='verified-piecewise-grid-lipschitz')))
def checked(x):
 roles={'protocol':'independent_archive_verifier','endpoints':'independent_marks_verifier','bracket':'independent_derivative_verifier'}
 ext={x[k]['id']:dict(kind=x[k]['kind'],role=roles[k],law=x[k]['law'],payload=digest(x[k]['body'])) for k in roles}
 c=json.dumps(dict(format='independent-verifier-output-v1',checks=ext)).encode()
 return trusted_checks(c,hashlib.sha256(c).hexdigest())
assert gate(b,checked(b))[0]=='AUDITABLE_FINITE_BRACKET'
for packet,key,val,label in [('endpoints','envelope_sha','4'*64,'endpoint envelope'),('bracket','d_convention','t0*chi1-t1*chi0','derivative certificate wrong'),('endpoints','channel_order',['t0','t1','chi0','chi1','s0','s1'],'wrong #53')]:
 x=copy.deepcopy(b);x[packet]['body'][key]=val
 status,why=gate(x,checked(x));assert status=='FAIL' and label in why; print(status,why)
status,why=gate(b,{});assert status=='FAIL' and 'external' in why;print(status,why)
try:trusted_checks(b'{}','0'*64)
except ValueError as e:print('FAIL',e)
else:raise AssertionError('untrusted catalogue')
print('PASS synthetic verified receipts and one-law routing')
