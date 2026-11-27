import copy,io,json,zlib
from pathlib import Path
from target import *
native=Path(sys.argv[1]); m=manifest(native); n=bind("0",731002,"fixture-only",m)
zero=[[[0.,0.] for _ in range(3)] for _ in range(3)]
base=dict(m=0.,sign=1,log_abs_pf=1.,negative_even_inertia=3888,source_residual=1e-16,minimum_abs_pivot=1.,plaquette_price=.1,channels=zero)
start=dict(n,kind="start",step=0,current=base)
batch=dict(n,kind="batch",step=288,retained=32,accepted=15,negative=0,min_trial_pivot=1.,max_trial_residual=1e-16,
 current=base,sum_abs_clipped=zero,sum_signed_clipped=zero,clip_hits=[[[0,0] for _ in range(3)] for _ in range(3)])
good=[start]+[dict(batch,step=k) for k in range(288,4353,32)]
def line(x):
 o=enc(x); return o+b" "+str(zlib.crc32(o)).encode()+b"\n"
def run(g): return verify(io.BytesIO(b"".join(map(line,g))),n,m)
assert run(good)["passed"]==129
assert m["clip"]==str(T) and m["mass_binary64_ratio"]==R
for key in M:
 j=bind(key,m["roster"][key][0],"m-pin",m)
 assert j["mass_binary64_ratio"]==R[key] and Fraction(mass64(key))>=Fraction(key)
 checkmark(dict(base,m=mass64(key)),key)
 if key!="0":
  try: checkmark(dict(base,m=math.nextafter(mass64(key),-math.inf)),key)
  except ValueError: pass
  else: raise AssertionError("adjacent binary64 accepted")
big=[[v[:] for v in u] for u in zero]; big[0][0][0]=32*T
assert run([start,dict(batch,sum_abs_clipped=big,sum_signed_clipped=big),*good[2:]])["passed"]==129
too_big=[[v[:] for v in u] for u in big]; too_big[0][0][0]+=1
bad={"changed_mass_ratio":dict(batch,mass_binary64_ratio=[1,1]),"above_certified_clip":dict(batch,sum_abs_clipped=too_big),"legacy_base":dict(batch,base=base),"base_runtime_mass":dict(batch,current=dict(base,m=-1/5184)),
 "different_seed":dict(batch,seed=731034),"only_one_source":dict(batch,source_sites=[0]),"digest":dict(batch,manifest_sha256="0"*64),
 "biased_rejects":dict(batch,retained=15),"inertia":dict(batch,current=dict(base,negative_even_inertia=3890)),
 "no_inverse":dict(batch,current=dict(base,minimum_abs_pivot=0.)),"extra_weight":dict(batch,weight=1.4),
 "failed_trial":dict(batch,max_trial_residual=1e-2),"negative_mass_zero":dict(batch,negative=1),"duplicate_step":dict(batch,step=0)}
for name,repl in bad.items():
 try: run([start,repl]+good[2:])
 except ValueError: pass
 else: raise AssertionError(name)
for name,ss in {"missing_end":good[:-1],"duplicate_end":good+good[-1:]}.items():
 try: run(ss)
 except ValueError: pass
 else: raise AssertionError(name)
print(json.dumps(dict(retained=4096,positive=2,mass_binary64_all_three=True,rejections=sorted([*bad,"missing_end","duplicate_end"]),new_physical_chain=False)))
