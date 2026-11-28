"""Check all 280 raw chunks, typed ten endpoint receipts, and common physical interval."""
from pathlib import Path
import json, sys, subprocess
from hashlib import sha256
from fractions import Fraction as F

def checkread(p,h):
    b=Path(p).read_bytes()
    assert sha256(b).hexdigest()==h
    return json.loads(b)
def run(p,*args):
    return subprocess.check_output([sys.executable,'-B','-W','error',p,*args])
anal=checkread('fifth-spin2-outer-b-highmass-analytic.json','9a9754edeafb1eb44885b886865e541bfed3012d886628a32d66aa4a71a790a7')
deck=checkread('fifth-spin2-outer-b-highmass-deck.json','03cb01c40748980c43f8e72d0d3ce793883756f6b3e62d3d810dabe401e2dc08')
ep=[];rows=[]
for i in range(10):
    stem=f'fifth-spin2-highmass-gj{i}'
    f=stem+'-endpoint.json';g=stem+'-verified.json'
    assert run(stem+'-merge.py')==Path(f).read_bytes()
    vb=run(stem+'-verify.py')
    assert vb==Path(g).read_bytes()
    v=json.loads(vb);r=json.loads(Path(f).read_bytes());ep.append(f)
    assert v['i']==i and sha256(Path(f).read_bytes()).hexdigest()==v['native_endpoint_sha']
    assert v['actual_native_cells']==1100736 and v['actual_independent_direct60']==1008
    assert r['actual_all_q_nodes']==28
    rows.append(dict(i=i,b0=v['b0_display'],signed_q_given_exact_b=v['native_full_fixed_b_true'],
        positive_outer_Gauss_weight=v['actual_positive_high_band_weight'],weighted_cutoff=v['native_cutoff_weighted_outer_term'],
        endpoint_path=f,endpoint_sha=v['native_endpoint_sha'],verified_path=g,verified_sha=sha256(vb).hexdigest(),
        raw_q_chunk_count=len(r['tree']),native_geometries=v['actual_native_cells'],direct60_controls=v['actual_independent_direct60']))
z=json.loads(run('fifth-spin2-outer-b-highmass-verify.py',*ep))
assert z['endpoint_receipt_hashes']==[x['endpoint_sha'] for x in rows]
cutoff=[sum(F(r['weighted_cutoff']['exact'][j])for r in rows)for j in (0,1)]
d=F(deck['uniform_signed_abs_addon_exact'])
assert list(map(F,z['signed_integral_exact']))==[cutoff[0]-d,cutoff[1]+d]
print(json.dumps(dict(**z,true_original_qs_reference_mass=anal['reference_b_mass_display'],
 true_original_qs_reference_mass_exact=anal['reference_b_mass_exact'],
 Gauss_weight_mass=deck['weight_mass_display'],weighted_cutoff_display=list(map(float,cutoff)),
 common_truth_tail_not_ten_independent_tails=deck['uniform_signed_abs_addon_display'],
 native_q_chunks=sum(r['raw_q_chunk_count'] for r in rows),
 native_geometries=sum(r['native_geometries'] for r in rows),
 independent_direct60_controls=sum(r['direct60_controls'] for r in rows),eligible_rows=rows,
 remaining_outside_b_not_evaluated=True,unprojected_h_not_evaluated=True)))
