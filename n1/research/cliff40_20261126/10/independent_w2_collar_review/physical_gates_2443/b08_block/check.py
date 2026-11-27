from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import json
from receipt import *
h=lambda s:sha256(s.encode()).hexdigest()
pins={k:h(k+"-algebra-fixture-only") for k in HASH_FIELDS}
base=dict(kind="fixture",pins=PINS,words=WORDS,mq_native_bare="0",beta_native="8",Z="1",source_origin=0,sink_center=12,width=2,Nt=36,normalization="sum_sum_divide_Vs_once",Vs=6**3,artifacts=pins)
# Original magnetic free angular/Fock reduction: vacuum, two upper/lower
# companions, equal excited w, overlap 9/4 per mode after spatial cancellation.
# A rational w is an arithmetic substitute; E=0 here is NOT native full electric.
w=F(1,10); Z=1+2*w**36; base["Z"]=str(Z)
packet={"manifest":base,"blocks":[]}
for k,l in RAILS:
    p,m=F(9,2)*w**k/(2*Z),F(9,2)*w**l/(2*Z)
    packet["blocks"].append(dict(binding=manifest_hash(base),k_l=[k,l],mask=pins["mask_hash" if k<l else "mask_transpose_hash"],I=["0","0",str(p+m)],gamma0=["0","0",str(p-m)]))
def bind(p):
    p["manifest"]["block_payload_hash"]=manifest_hash([{k:v for k,v in r.items() if k!="binding"} for r in p["blocks"]])
    for r in p["blocks"]: r["binding"]=manifest_hash(p["manifest"])
bind(packet)
out=main(packet,base)
assert out["K_plus"]==(0,0,F(9,2)*(w**11+w**9)/(2*Z))
assert out["K_minus"]==(0,0,F(9,2)*(w**21+w**23)/(2*Z))
assert out["K_plus"]!=out["K_minus"]
assert out["B_reverse_full"]==out["K_plus"][-1]+out["K_minus"][-1]
P=Path(__file__).parent
(P/"fixture.json").write_text(json.dumps(packet,indent=2)+"\n")
def bad(fn,trust=False):
    p=deepcopy(packet); fn(p)
    try: main(p,p["manifest"] if trust else base)
    except ValueError: return
    raise AssertionError("invalid receipt accepted")
bad(lambda p:p["manifest"].update(mq_native_bare="1/2"))
bad(lambda p:p["manifest"].update(Z="1"))
bad(lambda p:p["manifest"]["words"].update(boundary="periodic"))
bad(lambda p:p["manifest"]["artifacts"].update(CAR_tape_hash=h("reordered")))
bad(lambda p:p["manifest"]["words"].update(electric_order="flattened_same_slice"),True)
bad(lambda p:p["manifest"].update(sink_center=18),True)
bad(lambda p:p["blocks"][0].update(k_l=[21,11]))
bad(lambda p:p["blocks"][2].update(mask=pins["mask_hash"]))
def wrong_psd(p): p["blocks"][0].update(gamma0=["0","0","1"]); bind(p)
bad(wrong_psd,True)
bad(lambda p:p["blocks"][0].update(I=["0","0","2"]))
bad(lambda p:p["blocks"][0].update(binding="0"*64))
bad(lambda p:p["manifest"]["artifacts"].update(Eadj_hash=pins["E_hash"]),True)
try: main(packet,base,require_native=True)
except ValueError: pass
else: raise AssertionError("fixture claimed as actual native")
print("PASS exact magnetic companion rails plus 13 rejection controls")
