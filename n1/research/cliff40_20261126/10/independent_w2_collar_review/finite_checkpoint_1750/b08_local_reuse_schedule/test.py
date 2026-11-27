from schedule import *
prep,sv=cal(*sys.argv[1:3]); N="frozen-native"; m=(-222399981598543,9223372036854775808)
old="A-archive"; after="B-fixed"; cport=(7,43,1); k0=Key(old,m,cport,N); k1=Key(after,m,cport,N)
# Mock independently authenticated evidence; never produced by user records.
def verified(x,y):
 if y!=old:return None
 if x.cert_hash=="stationary-c" and x.key==k0:return "valid-stationary"
 if x.cert_hash=="composed-c" and x.key==k1 and x.transition=="A-then-B":return "valid-composed"
 return None
def req(i,key=k1,meth="compose",cert="composed-c",ts="A-then-B",unc=False):
 return Request(str(i),key,meth,old,ts,cert,"work-"+str(i),unc)
lo=[req("valid"),req("repeat"),req("stale",cert="stationary-c"),req("future",unc=True),req("mass",Key(after,(0,1),cport,N)),req("port",Key(after,m,(0,6,2),N))]
hi=[req(i) for i in range(6)]
a=admission(lo,verified,old,prep,sv,20_000_000)
assert a["decision"]=="on-demand" and a["hits"]==2 and a["cutoff"]==6
b=admission(hi,verified,old,prep,sv,20_000_000)
assert b["decision"]=="prefetch" and b["hits"]==6
assert admission(hi,verified,old,prep,sv,1)["decision"]=="on-demand"
assert admission(hi,None,old,prep,sv,20_000_000)["hits"]==0
assert admission(hi,verified,old,prep*2,sv,20_000_000)["decision"]=="on-demand"
try:admission(hi+hi,verified,old,prep,sv,20_000_000)
except ValueError:pass
else:raise AssertionError("replayed events counted")
from dataclasses import replace
assert admission(hi[:-1]+[replace(hi[-1],work_digest=hi[0].work_digest)],verified,old,prep,sv,20_000_000)["decision"]=="on-demand"
print(json.dumps(dict(low_reuse=a,six_proven_hits=b,fixture_count=7,sampling=False),sort_keys=True))
