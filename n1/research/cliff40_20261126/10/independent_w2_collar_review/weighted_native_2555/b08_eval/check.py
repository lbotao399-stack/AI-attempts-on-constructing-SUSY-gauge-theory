from receipt import *
from copy import deepcopy
h=lambda s:dig({"fixture_only":s})
def row(m,sign):
    return dict(m=str(m),evidence={x:h(x) for x in "producer same_transfer source_E source_M source_full adjoint_CAR vacuum directed_mask port_intervals".split()},
      tau1=["1","1"],tau2=["0","0"],R1=["0","0"],R2=[str(sign),str(sign)],u1="1",u2="0",
      near_A="1/1000000",near_B="1/1000000",near_cap="1/1000000",middle=[str(sign*F(1,10**6))]*2,middle_omitted="0",
      h36_lower="1",h32_upper=None,heat_candidates=[dict(p=1,hp_upper="2",ratio_upper="2",evidence=h("heat"))],
      far_Aop="1/10000",far_Bop="1/10000",far_geom="1/10000")
rows=[row(-ETA,1),row(ETA,-1)]
ctx=dict(scope="fixture",Nt=36,Ns=36,beta="8",boundary="original_temporal_AP_spatial_periodic_no_screw",point_or_sum="sum_sum_divide_Vs_once",wards=WARDS,near_ratio="101/100",far_ratio="4",p_margin="3/40000000",direction="positive_then_negative",payload_hash=dig(rows))
packet=dict(manifest=ctx,endpoints=rows)
assert evaluate(packet,ctx,False)["status"]=="PLUMBING_ONLY"
def refusal(transform,rehash=False,allow_fixture=True):
    P=deepcopy(packet); transform(P)
    T=P["manifest"] if rehash else ctx
    if rehash:P["manifest"]["payload_hash"]=dig(P["endpoints"])
    try:evaluate(P,T,not allow_fixture)
    except (ValueError,KeyError):return
    raise AssertionError("invalid evidence accepted")
refusal(lambda x:None, allow_fixture=False)
refusal(lambda x:x["endpoints"][0].update(m="0"),True)
refusal(lambda x:x["manifest"].update(beta="4"))
refusal(lambda x:x["manifest"].update(boundary="P"),True)
refusal(lambda x:x["endpoints"][0].update(near_cap="0"),True)
refusal(lambda x:x["endpoints"][0].update(far_geom="0"),True)
refusal(lambda x:x["endpoints"][0]["evidence"].update(source_E=x["endpoints"][0]["evidence"]["source_M"]),True)
refusal(lambda x:x["endpoints"][0]["heat_candidates"][0].update(ratio_upper="1"),True)
refusal(lambda x:x["endpoints"][0].update(middle=["3","4"]))
refusal(lambda x:x["endpoints"][0].update(heat_candidates=[]),True)
P=deepcopy(packet);P["endpoints"][1]["middle"]=["0","0"];P["manifest"]["payload_hash"]=dig(P["endpoints"])
assert evaluate(P,P["manifest"],False)["status"]=="NEAR_FAR_INTERVAL_SIGN_NOT_CERTIFIED"
# Exact unbounded heat-ratio counterexample at fixed normalized h36=2.
for n in (2,3,5):
    multiplicity=n**36
    assert 1+multiplicity*F(1,n)**36==2
    assert (1+multiplicity*F(1,n)**32)/2==F(1+n**4,2)
print("PASS external fixture binding, ten rejection controls, sign fail-closed, heat-ratio obstruction")
