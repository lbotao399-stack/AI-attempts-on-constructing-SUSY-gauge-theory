import hashlib,json,re
from fractions import Fraction as Q
from b08_double_stop import stop
CHANNEL=['chi0','chi1','t0','t1','s0','s1']
LAW_FIELDS={'measure','source_commit','envelope_sha','sampler_sha','protocol_sha','normalization','probe','channel_order','range'}
KINDS={'protocol_pass','endpoints_simultaneous','bracket_derivative'}
def digest(x):return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()
def hash64(x):return type(x) is str and re.fullmatch('[0-9a-f]{64}',x) is not None
def gate(bundle,checks):
 def ck(v,why):
  if not v:raise ValueError(why)
 try:
  ck(type(bundle) is dict and set(bundle)=={'law','protocol','endpoints','bracket'},'strict bundle schema')
  law=bundle['law']
  ck(set(law)==LAW_FIELDS and law['measure']=='original-bounded-ward-signed' and law['normalization']=='one-fixed-envelope-over-mass-bracket','unrecognized law')
  ck(re.fullmatch('[0-9a-f]{40}',law['source_commit']) is not None,'source pin required')
  ck(all(hash64(law[x]) for x in ('envelope_sha','sampler_sha','protocol_sha')),'incomplete law dependencies')
  ck(law['probe'] in ('electric','magnetic','full') and law['channel_order']==CHANNEL,'wrong #53 channel order or probe')
  lo,hi=law['range']
  ck(Q(lo)<Q(hi),'invalid mass range')
  lawid=digest(law)
  for attribute,kind,role in [('protocol','protocol_pass','independent_archive_verifier'),('endpoints','endpoints_simultaneous','independent_marks_verifier'),('bracket','bracket_derivative','independent_derivative_verifier')]:
   r=bundle[attribute]
   ck(set(r)=={'kind','id','law','body'} and kind==r['kind'] and hash64(r['id']),'typed receipt missing')
   ck(r['law']==lawid,attribute+' receipt belongs to another law')
   v=checks.get(r['id'])
   ck(v and v==dict(kind=kind,role=role,law=lawid,payload=digest(r['body'])),attribute+' lacks authenticated external verification')
  a=bundle['protocol']['body'];ends=bundle['endpoints']['body'];w=bundle['bracket']['body']
  ck(a==dict(status='RETAINED_PROTOCOL_VERIFIED',protocol_sha=law['protocol_sha'],source_commit=law['source_commit']),'protocol receipt invalid')
  ck(set(ends)=={'intervals','envelope_sha','channel_order','simultaneous_method'} and
     ends['envelope_sha']==law['envelope_sha'],'endpoint envelope mismatch')
  ck(ends['channel_order']==CHANNEL,'wrong #53 channel order')
  ck(ends['simultaneous_method'] in ('predeclared-bonferroni','predeclared-max-statistic'),'no simultaneous coverage')
  ep=ends['intervals']
  ck(len(ep)==2 and [Q(r['m']) for r in ep]==[Q(lo),Q(hi)],'endpoint masses not routed to this bracket')
  ck(set(w)=={'grid','Ld','Lz','envelope_sha','normalization','d_convention','z_convention','range','method'},'strict bracket witness schema')
  ck(w['envelope_sha']==law['envelope_sha'] and w['normalization']==law['normalization'],'derivative certificate convention/envelope mismatch')
  ck(w['d_convention']=='chi0*t1-chi1*t0' and w['z_convention']=='E[P_m/W]' and
     [Q(x) for x in w['range']]==[Q(lo),Q(hi)] and w['method']=='verified-piecewise-grid-lipschitz','derivative certificate wrong mass/convention')
  return stop(ep,w['grid'],w['Ld'],w['Lz'])
 except (ValueError,TypeError,KeyError,AttributeError,ZeroDivisionError) as e:
  return 'FAIL',str(e)
def trusted_checks(catalogue_bytes, verifier_supplied_digest):
 # Pin must be obtained from trusted review state, never from candidate bundle.
 if not hash64(verifier_supplied_digest) or hashlib.sha256(catalogue_bytes).hexdigest()!=verifier_supplied_digest:
  raise ValueError('external trust catalogue pin mismatch')
 c=json.loads(catalogue_bytes)
 if type(c) is not dict or set(c)!={'format','checks'} or c['format']!='independent-verifier-output-v1' or type(c['checks']) is not dict:raise ValueError('external trust catalogue type invalid')
 return c['checks']
if __name__=='__main__':
 import sys
 b,cat,pin=sys.argv[1:]
 try:
  c=trusted_checks(open(cat,'rb').read(),pin)
  print(*gate(json.load(open(b)),c),sep=': ')
 except ValueError as e:print('FAIL: '+str(e))
