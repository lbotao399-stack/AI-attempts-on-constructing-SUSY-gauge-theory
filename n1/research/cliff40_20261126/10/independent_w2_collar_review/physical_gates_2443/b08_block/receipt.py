"""Structural and exact finite algebra validation; not an independent trace supplier."""
from fractions import Fraction as F
from hashlib import sha256
import json,re
PINS={
 "ward_blob":"6ba66af49d6d1b7c92b030c2ca137bc2cb092a71",
 "stage41_sha256":"aa2a8bceea2a7e4cd742820abcd86bb15d84f74126b8be89b7c3e31b9524c53a",
 "stage25_sha256":"2957edc0d24f105e3a76027259bd089a6a7ae08cb2b47fe95d146829b0970de3",
}
WORDS={
 "boundary":"temporal_AP_spatial_P",
 "phase":"original_oriented_Majorana_Berezin",
 "projection":"tr_CG_and_tr_Cgamma0G",
 "physical_trace":"Gauss_ordinary_trace",
 "source":"chi=E+M",
 "magnetic_order":"canonical_one_slice_TBT",
 "electric_order":"two_full_steps_original_temporal_halves_CAR_rows_original_order",
 "electric_adjoint":"reverse_conjugate_complete_electric_tape_no_magnetic_alias",
 "separated":"complete_separated_marks_no_shared_boundary",
}
RAILS=((11,21),(9,23),(21,11),(23,9))
HASH_FIELDS=("transfer_hash","normalizer_hash","CAR_tape_hash","E_hash","Eadj_hash","M_hash","Madj_hash","mask_hash","mask_transpose_hash","producer_trace_hash")
HEX=re.compile(r"[0-9a-f]{64}\Z")
def fail(c,msg):
    if not c: raise ValueError(msg)
def val(x):
    fail(isinstance(x,str),"rational string required")
    f=F(x); fail(str(f)==x,"noncanonical rational")
    return f
def manifest_hash(obj):
    return sha256(json.dumps(obj,sort_keys=True,separators=(",",":")).encode()).hexdigest()
def vmat(x):
    fail(isinstance(x,list) and len(x)==3,"EE/EM_real/MM expected")
    return tuple(val(t) for t in x)
def psd(x):
    a,b,c=x
    return a>=0 and c>=0 and a*c>=b*b
def same(a,b,s=1):
    return tuple(x+s*y for x,y in zip(a,b))
def main(env,trusted,require_native=False):
    # 'trusted' must come from independent source custody, NEVER from env inside actual ingestion.
    fail(env.get("manifest")==trusted,"mass/phase/pins/denominator/artifact context mismatch")
    m=env["manifest"]; ident=manifest_hash(trusted)
    fail(m.get("pins")==PINS and m.get("words")==WORDS,"original source convention mismatch")
    fail(m.get("kind") in {"fixture","native_n36"},"scope missing")
    fail(not require_native or m["kind"]=="native_n36","fixture not production evidence")
    for k in ("mq_native_bare","beta_native","Z"):
        val(m[k])
    fail(val(m["Z"])>0,"physical AP Z must be positive")
    fail(m.get("source_origin")==0 and m.get("sink_center")==12 and m.get("width")==2 and m.get("Nt")==36,"native timing mismatch")
    fail(m.get("normalization")=="sum_sum_divide_Vs_once" and type(m.get("Vs"))==int and m["Vs"]>0,"invalid source normalization")
    if m["kind"]=="native_n36":
        fail(m["Vs"]==36**3,"N36 native spatial volume mismatch")
    fail(set(m["artifacts"])==set(HASH_FIELDS) and all(isinstance(v,str) and HEX.fullmatch(v) for v in m["artifacts"].values()),"invalid trace/source artifact pins")
    fail(m["artifacts"]["E_hash"]!=m["artifacts"]["Eadj_hash"],"electric adjoint tape not independently pinned")
    rows=env["blocks"]
    fail(len(rows)==4,"all four oriented rails required")
    slots=[{k:v for k,v in r.items() if k!="binding"} for r in rows]
    fail(m.get("block_payload_hash")==manifest_hash(slots),"block value digest mismatch")
    out=[]
    for j,row in enumerate(rows):
        fail(row["binding"]==ident,"row context binding mismatch")
        fail(tuple(row["k_l"])==RAILS[j] and sum(row["k_l"])+2*m["width"]==m["Nt"],"original arc sequence mismatch")
        key="mask_hash" if j<2 else "mask_transpose_hash"
        fail(row["mask"]==m["artifacts"][key],"oriented mask mismatch")
        a,b=vmat(row["I"]),vmat(row["gamma0"])
        p=tuple(x/2 for x in same(a,b))
        q=tuple(x/2 for x in same(a,b,-1))
        fail(psd(p) and psd(q),"spin sectors are not both PSD")
        out.append((p,q))
    # Blocks are normalized by 2*Vs*Z upstream; no second normalization.
    fore=tuple(same(out[0][i],out[1][i]) for i in (0,1))
    back=tuple(same(out[2][i],out[3][i]) for i in (0,1))
    B=sum(a+2*b+c for a,b,c in back)
    return dict(K_plus=fore[0],K_minus=fore[1],B_reverse_full=B)
