import io,json,sys,zlib
from pathlib import Path
from qual import load,identity,verify
v=load(Path(sys.argv[1])); n=Path(sys.argv[2])
success=[]; rejects=[]
def ro(x):
 a=v.enc(x); return a+b" "+str(zlib.crc32(a)).encode()+b"\n"
def stream(rs): return io.BytesIO(b"".join(ro(x) for x in rs))
for mass in v.M:
 f=v.manifest(n); seed=f["roster"][mass][0]; m,t,p=identity(v,n,mass,seed,"offline-fixture")
 z=[[[0,0] for _ in range(3)] for _ in range(3)]
 a=dict(m=v.mass64(mass),sign=1,negative_even_inertia=3888,minimum_abs_pivot=1.,log_abs_pf=2.,plaquette_price=.2,source_residual=1e-16,channels=z)
 start=dict(t,kind="start",step=0,observed_steps=0,current=a)
 gate=dict(t,kind="gate",step=8,observed_steps=8,accepted=4,negative=0,current=a,min_trial_pivot=1.,max_trial_residual=1e-14)
 done=dict(gate,kind="qualification_batch",step=40,observed_steps=32,accepted=7,sum_abs_clipped=z,sum_signed_clipped=z,clip_hits=z)
 assert verify(v,stream([start,gate,done]),m,t)["full_run_rows"]==0
 success.append(mass)
 for k,rows in {"missing8":[start,done],"missing32":[start,gate],"wrong_mass":[start,dict(gate,current=dict(a,m=-1/5184)),done],"grade_sanitized":[start,gate,dict(done,qualification_only=False)],"wrong_protocol":[dict(start,protocol=m["protocol"]),gate,done],"wrong_trial":[start,dict(gate,min_trial_pivot=0),done],"reweight":[start,dict(gate,endpoints=[]),done],"not_residence":[start,gate,dict(done,observed_steps=7)]}.items():
  try: verify(v,stream(rows),m,t)
  except ValueError: rejects.append((mass,k))
  else: raise AssertionError((mass,k))
 full=v.bind(mass,seed,"offline-fixture",m)
 try: v.verify(stream([start,gate,done]),full,m)
 except ValueError: rejects.append((mass,"rejected_by_original_full_verifier"))
 else: raise AssertionError("qual leaked into full")
 print(json.dumps(dict(mass=mass,qualification_only=True,gate=8,receipt=32,full_verifier_rejected=True)))
print(json.dumps(dict(passed=len(success),rejects=len(rejects),native_sampling_started=False)))
