"""Structural/authenticated byte-identity gate; not a proof of producer math."""
import argparse, hashlib, json, re, sys
from fractions import Fraction
from pathlib import Path

class Reject(ValueError): pass
SCOPE = "FINITE_N6_N2_ORIGINAL_NATIVE_ONE_STEP_STRUCTURE_ONLY"
PINS = {
    "october_commit": "3456e5e75cf8d4cd558955a5c7638fba2d68f464",
    "patch_blob": "1ba0ee683120d9355e9501b8139a31e8b8b752b8",
    "block_blob": "b5b53828c5fb3fe94e1a69a4b0a24625371290ad",
    "ward_sample_blob": "6ba66af49d6d1b7c92b030c2ca137bc2cb092a71",
    "signed_transfer_commit": "1f9df8b325dca7c0d137287ecfdf3af09b258357",
}
EDGE_IDS = tuple(f"{n:04b}:{a}" for n in range(16) for a in range(4))
ROOT = {"scope","pins","geometry","measure","edge_partition","tag_basis","readout","artifacts"}

def check(test, why):
    if not test: raise Reject(why)
def keys(v, names, why):
    check(type(v) is dict and set(v)==set(names),why)
def sha(b): return hashlib.sha256(b).hexdigest()
def h256(s): return isinstance(s,str) and re.fullmatch(r"[0-9a-f]{64}",s) is not None
def jbytes(o): return json.dumps(o,sort_keys=True,ensure_ascii=True,separators=(",",":")).encode()
def uniq(pairs):
    values={}
    for k,v in pairs:
        check(k not in values,"DUPLICATE_JSON_KEY")
        values[k]=v
    return values
def rational(s):
    check(isinstance(s,str) and re.fullmatch(r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?",s) is not None,"CANONICAL_RATIONAL")
    f=Fraction(s)
    check(str(f)==s,"CANONICAL_RATIONAL")
    return f

def shape(o):
    keys(o,ROOT,"MANIFEST_FIELDS")
    check(o["scope"]==SCOPE and o["pins"]==PINS,"SCOPE_OR_SOURCE_PIN")
    check(jbytes(o["geometry"])==jbytes({"fine_side":6,"coarse_side":2,"L":3,"J":4,"dimension":4}),"GEOMETRY")
    m=o["measure"]
    keys(m,("mass","beta_W","z","fermions","orientation","noise_convention","frame_cut","predictor_cut","axial_factor","fine_field_sha256"),"MEASURE_FIELDS")
    check(abs(rational(m["mass"]))<=Fraction(1,41472) and rational(m["z"])>=0 and m["beta_W"]=="8","MASS_OR_BETA")
    n=43**4
    check((m["frame_cut"],m["predictor_cut"],m["axial_factor"])==(str(Fraction(1,512*n**2)),"1/2",str(12*n*21+1)),"KERNEL_CHOICES")
    check((m["fermions"],m["orientation"],m["noise_convention"])==("AP_TIME","PINNED_ORIENTED_UNLIFTED","SU2_HAAR_NORMALIZED_EXP_Z_TRACE_VQINV"),"MEASURE_CONVENTION")
    check(h256(m["fine_field_sha256"]),"FINE_DIGEST")
    g=o["edge_partition"]
    keys(g,("retained","marginalized"),"EDGE_PARTITION_FIELDS")
    check(type(g["retained"]) is list and type(g["marginalized"]) is list,"EDGE_PARTITION_LIST")
    ids=[]
    for e in g["retained"]:
        keys(e,("edge","terminal_sha256"),"RETAINED_ROW")
        check(type(e["edge"]) is str and h256(e["terminal_sha256"]),"TERMINAL_BINDING")
        ids.append(e["edge"])
    mid=g["marginalized"]
    check(all(type(e) is str for e in mid),"MARGINAL_ID")
    check(ids==sorted(set(ids)) and mid==sorted(set(mid)) and sorted(ids+mid)==list(EDGE_IDS),"EDGE_PARTITION_INCOMPLETE_OR_REINDEXED")
    b=o["tag_basis"]
    keys(b,("mode","basis_sha256","state_artifact"),"TAG_BASIS_FIELDS")
    expected=sha(jbytes({"pins":o["pins"],"geometry":o["geometry"],"measure":m,"edge_partition":g}))
    check(b["basis_sha256"]==expected,"STALE_POSTERIOR_BASIS")
    check(b["mode"] in ("EXACT_MARGINAL","EXACT_JOINT_RESOLVED_TAGS"),"TAG_MODE")
    check(b["state_artifact"] in o["artifacts"],"MISSING_TAG_STATE")
    r=o["readout"]
    keys(r,("mode","normalization","score_reported_sign"),"READOUT_FIELDS")
    check(r["mode"]==b["mode"] and r["normalization"]=="LOG_LIKELIHOOD_INCLUDES_RETAINED_NOISE_Z_ONLY","READOUT_MODE_OR_Z")
    check(r["score_reported_sign"] in (None,"POSITIVE","NEGATIVE","ZERO"),"READOUT_SIGN_LABEL")
    a=o["artifacts"]
    check(type(a) is dict and a,"ARTIFACTS")
    for name,digest in a.items():
        check(re.fullmatch(r"[A-Za-z0-9_.-]+",name) is not None and name not in (".","..") and h256(digest),"ARTIFACT_NAME_OR_DIGEST")

def load(data): return json.loads(data,object_pairs_hook=uniq)
def validate(expected_raw, expected_sha, candidate_raw, directory):
    check(h256(expected_sha) and sha(expected_raw)==expected_sha,"UNTRUSTED_EXPECTED_MANIFEST")
    expected,candidate=load(expected_raw),load(candidate_raw)
    shape(expected); shape(candidate)
    # Signs are diagnostic. A fresh sign label alone neither invalidates nor authenticates replay.
    for field in ROOT-{"readout"}:
        check(jbytes(candidate[field])==jbytes(expected[field]),"TRUSTED_"+field.upper()+"_MISMATCH")
    for field in set(expected["readout"])-{"score_reported_sign"}:
        check(jbytes(candidate["readout"][field])==jbytes(expected["readout"][field]),"TRUSTED_READOUT_MISMATCH")
    for name,digest in candidate["artifacts"].items():
        p=Path(directory)/name
        check(p.is_file() and not p.is_symlink(),"MISSING_OR_SYMLINK_ARTIFACT")
        check(sha(p.read_bytes())==digest,"ARTIFACT_BYTES_MISMATCH")
    return SCOPE

def main():
    a=argparse.ArgumentParser()
    a.add_argument("--trusted",type=Path,required=True)
    a.add_argument("--expected-sha256",required=True)
    a.add_argument("--candidate",type=Path,required=True)
    a.add_argument("--artifacts",type=Path,required=True)
    x=a.parse_args()
    try: print(validate(x.trusted.read_bytes(),x.expected_sha256,x.candidate.read_bytes(),x.artifacts))
    except (OSError,ValueError,TypeError,KeyError) as e:
        print("REJECT:",e,file=sys.stderr)
        return 2
    return 0
if __name__=="__main__":sys.exit(main())
