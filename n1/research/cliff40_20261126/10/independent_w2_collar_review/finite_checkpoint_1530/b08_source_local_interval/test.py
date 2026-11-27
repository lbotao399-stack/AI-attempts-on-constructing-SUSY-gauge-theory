from local import *
from gate import *
x=F(1,32768)
assert cap(0,1,F(0))<cap(0,0,F(0))<cap(2,0,F(0))==46232571
tr=dict(protocol="draft",runner_digest="a"*64,roster_digest="b"*64,deployed_mass_ratio=[0,1],target_law="abs",coordinate="0:0:0",clip=cap(0,0,F(0)),tape_design_digest="c"*64,failure_policy_digest="d"*64)
ev={k:format(i,"064x") for i,k in enumerate(BOUND_KEYS,1)}
canonical=scope(tr)
def trusted(h,k,s):
 return F(1,100) if s==canonical and ev[k]==h else None
b=resolve(tr,ev,trusted)
assert shift_finite_envelope(tr,ev,trusted,F(-1),F(1))==(F(-26,25),F(26,25))
for td,ed,cb in [(tr,ev,None),(dict(tr,coordinate="2:0:0"),ev,trusted),(tr,{**ev,"mix_bias":True},trusted),(tr,ev,lambda *_: True),(tr,{k:v for k,v in ev.items() if k!="mix_bias"},trusted),(dict(tr,deployed_mass_ratio=[-1,41471]),ev,trusted),(tr,{**ev,"trajectory_variance":"0"*64},trusted)]:
 try: resolve(td,ed,cb)
 except ValueError: pass
 else: raise AssertionError((td,ed))
print("9 scope/moment fixtures passed; no real confidence evidence")
