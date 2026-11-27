"""Exact-rational B08 diagnostic endpoint evaluator; does not validate physics inputs."""
from fractions import Fraction as F
from hashlib import sha256
import json,re
ETA=F(1,20155392)
HEX=re.compile(r"[0-9a-f]{64}\Z")
WARDS="native-chiE-chiB-full-chi-C-Cgamma0-ordered-CAR"
def fail(ok,msg):
    if not ok:raise ValueError(msg)
def fields(x,w):
    fail(isinstance(x,dict) and set(x)==set(w.split()),"wrong/missing/repeated schema field")
def q(x):
    fail(isinstance(x,str),"canonical rational string required")
    v=F(x)
    fail(str(v)==x,"noncanonical rational")
    return v
def iv(x):
    fail(isinstance(x,list) and len(x)==2,"interval shape required")
    a,b=map(q,x);fail(a<=b,"reversed interval")
    return a,b
def dig(x):
    return sha256(json.dumps(x,sort_keys=True,separators=(",",":")).encode()).hexdigest()
def wordhash(x):
    fail(isinstance(x,str) and HEX.fullmatch(x),"expected SHA256")
def ratpos(x,nn=False):
    y=q(x);fail(y>=0 if nn else y>0,"invalid outward magnitude")
    return y
def endpoint(data,kind):
    fields(data,"m evidence tau1 tau2 R1 R2 u1 u2 near_A near_B near_cap middle middle_omitted h36_lower h32_upper heat_candidates far_Aop far_Bop far_geom")
    fail(isinstance(data["evidence"],dict),"evidence must bind complete source data")
    fields(data["evidence"],"producer same_transfer source_E source_M source_full adjoint_CAR vacuum directed_mask port_intervals")
    for h in data["evidence"].values():wordhash(h)
    fail(data["evidence"]["source_E"]!=data["evidence"]["source_M"],"original electric/magnetic tapes cannot alias")
    us=[q(data[k]) for k in ("u1","u2")]
    t=[iv(data[k]) for k in ("tau1","tau2")]
    R=[iv(data[k]) for k in ("R1","R2")]
    et=[max(abs(x-u) for x in v) for u,v in zip(us,t)]
    Er=et[0]*max(map(abs,R[1]))+et[1]*max(map(abs,R[0]))
    na,nb,nc=[ratpos(data[k],True) for k in ("near_A","near_B","near_cap")]
    fail(nc**2>=na*nb,"invalid near Cauchy split cap")
    qnear=F(201,20201)
    near=qnear*nc
    mid=iv(data["middle"]); em=ratpos(data["middle_omitted"],True)
    h36=ratpos(data["h36_lower"])
    fail(h36>=1,"scaled physical vacuum h36>=1")
    rr=[]
    if data["h32_upper"] is not None:
        h32=ratpos(data["h32_upper"]);fail(h32>=h36,"inconsistent same transfer")
        rr.append(h32/h36)
    fail(isinstance(data["heat_candidates"],list),"heat evidence list required")
    for k in data["heat_candidates"]:
        fields(k,"p hp_upper ratio_upper evidence")
        wordhash(k["evidence"])
        p=k["p"];fail(type(p)==int and 1<=p<32,"bad ladder exponent")
        hp=ratpos(k["hp_upper"]);r=ratpos(k["ratio_upper"])
        fail(hp>=h36 and r>=1,"invalid AP heat ladder")
        fail(r**(36-p)*h36**4>=hp**4,"invalid Hölder heat ratio upper")
        rr.append(r)
    fail(rr,"missing actual same-transfer ratio bound")
    a,b,c=[ratpos(data[k],True) for k in ("far_Aop","far_Bop","far_geom")]
    fail(c*c>=a*b,"invalid far operator product cap")
    B=F(4); Qf=sum(B**(-k) for k in (9,11,21,23))
    far=Qf*min(rr)*c/(2*36**3)
    e=near+far+em+Er
    return [mid[0]-e,mid[1]+e],dict(near=near,far=far,middle_omitted=em,tau_projection=Er,ratio=min(rr))
def evaluate(packet,trusted,require_native=True):
    # trusted is from OUTSIDE the candidate receipt, independently validated and not copied from packet.
    fields(packet,"manifest endpoints")
    fail(packet["manifest"]==trusted,"stale or self-substituted context")
    fields(trusted,"scope Nt Ns beta boundary point_or_sum wards near_ratio far_ratio p_margin direction payload_hash")
    wordhash(trusted["payload_hash"])
    fail(trusted["scope"] in ("fixture","native_n36_external"),"scope missing")
    fail(not require_native or trusted["scope"]=="native_n36_external","plumbing fixture not native evidence")
    fail(trusted["Nt"]==36 and trusted["Ns"]==36 and trusted["beta"]=="8","not original N36 beta8")
    fail(trusted["boundary"]=="original_temporal_AP_spatial_periodic_no_screw" and trusted["wards"]==WARDS,"source/phase mismatch")
    fail(trusted["point_or_sum"]=="sum_sum_divide_Vs_once","invalid common spatial normalization")
    fail(trusted["near_ratio"]=="101/100" and trusted["far_ratio"]=="4","window boundary mismatch")
    fail(trusted["direction"] in ("positive_then_negative","negative_then_positive"),"sign convention not declared")
    margin=ratpos(trusted["p_margin"])
    rows=packet["endpoints"]
    fail(isinstance(rows,list) and len(rows)==2 and dig(rows)==trusted["payload_hash"],"endpoint payload stale or incomplete")
    fail([q(x["m"]) for x in rows]==[-ETA,ETA],"same-law opposite bare endpoints missing")
    D=[endpoint(row,trusted["scope"]) for row in rows]
    signs=[1,-1] if trusted["direction"]=="positive_then_negative" else [-1,1]
    passes=all(iv0[0]>margin if sign>0 else iv0[1]<-margin for (iv0,_),sign in zip(D,signs))
    status="NEAR_FAR_INTERVAL_SIGN_NOT_CERTIFIED"
    if passes:status="PLUMBING_ONLY" if trusted["scope"]=="fixture" else "P_ENDPOINTS_CERTIFIED_FROM_TRUSTED_INPUTS_D_UNKNOWN"
    return dict(status=status,endpoint_bounds=D,D_bracket="UNKNOWN_NOT_EVALUATED")
