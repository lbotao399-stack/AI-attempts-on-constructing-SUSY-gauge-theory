from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
x=run_path(str(Path(__file__).with_name("c15_n6_cache_manifest.py")))
four=run_path(str(Path(__file__).with_name("verify_c15_n6_four_edge_evidence_limit.py")))
sha,jbytes,validate=x["sha"],x["jbytes"],x["validate"]
n=43**4
def basis(o):
    return sha(jbytes({k:o[k] for k in ("pins","geometry","measure","edge_partition")}))
def test(path):
    state=b"fixture only: exact tag-state bytes"
    (path/"tags.json").write_bytes(state)
    ids=x["EDGE_IDS"]
    retained=["0000:0","0000:1","0000:2"]
    o=dict(scope=x["SCOPE"],pins=x["PINS"],geometry=dict(fine_side=6,coarse_side=2,L=3,J=4,dimension=4),
           measure=dict(mass="0",beta_W="8",z="1",fermions="AP_TIME",orientation="PINNED_ORIENTED_UNLIFTED",
                        noise_convention="SU2_HAAR_NORMALIZED_EXP_Z_TRACE_VQINV",
                        fine_field_sha256=sha(b"fictional test field"),frame_cut=str(Fraction(1,512*n*n)),
                        predictor_cut="1/2", axial_factor=str(12*n*21+1)),
           edge_partition={"retained":[{"edge":e,"terminal_sha256":sha(e.encode())} for e in retained],
                           "marginalized":[e for e in ids if e not in retained]},
           tag_basis=dict(mode="EXACT_MARGINAL",basis_sha256="",state_artifact="tags.json"),
           readout=dict(mode="EXACT_MARGINAL",normalization="LOG_LIKELIHOOD_INCLUDES_RETAINED_NOISE_Z_ONLY",
                        score_reported_sign="POSITIVE"),artifacts={"tags.json":sha(state)})
    o["tag_basis"]["basis_sha256"]=basis(o)
    trusted=jbytes(o); trusted_sha=sha(trusted)
    def ok(v): assert validate(trusted,trusted_sha,jbytes(v),path)==x["SCOPE"]
    def reject(v,why):
        try: ok(v)
        except x["Reject"] as e: assert str(e)==why,(e,why)
        else: raise AssertionError("false accept")
    ok(o)
    # Authentic four-edge replay above establishes that the stale and correct signs can match.
    old=deepcopy(o); g=old["edge_partition"]; old_edge="1000:0"
    g["marginalized"].remove(old_edge); g["retained"].append({"edge":old_edge,"terminal_sha256":sha(b"old terminal")})
    old["tag_basis"]["basis_sha256"]=basis(old)
    stale=deepcopy(o); stale["tag_basis"]=deepcopy(old["tag_basis"])
    assert stale["readout"]["score_reported_sign"]==o["readout"]["score_reported_sign"]=="POSITIVE"
    reject(stale,"STALE_POSTERIOR_BASIS")
    # Claiming current basis while binding unchanged wrong bytes cannot pass independent payload anchor.
    stale["tag_basis"]["basis_sha256"]=basis(o)
    stale["artifacts"]["tags.json"]=sha(b"old posterior")
    reject(stale,"TRUSTED_ARTIFACTS_MISMATCH")
    bad=deepcopy(o); bad["edge_partition"]["marginalized"].pop()
    reject(bad,"EDGE_PARTITION_INCOMPLETE_OR_REINDEXED")
    bad=deepcopy(o); bad["scope"]="CALENDAR"
    reject(bad,"SCOPE_OR_SOURCE_PIN")
    bad=deepcopy(o); bad["readout"]["normalization"]="UNNORMALIZED"
    reject(bad,"READOUT_MODE_OR_Z")
    try: validate(trusted,"0"*64,trusted,path)
    except x["Reject"] as e: assert str(e)=="UNTRUSTED_EXPECTED_MANIFEST"
    else: raise AssertionError("untrusted root")
    (path/"tags.json").write_bytes(b"mutated bytes")
    reject(o,"ARTIFACT_BYTES_MISMATCH")
with TemporaryDirectory() as temp: test(Path(temp))
print("valid structure and independently pinned bytes pass; same-sign stale frame/forged tag payload/wrong Z/Calendar fail")
