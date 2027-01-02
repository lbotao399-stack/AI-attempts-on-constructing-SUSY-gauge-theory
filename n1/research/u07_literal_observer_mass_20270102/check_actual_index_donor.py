#!/usr/bin/env python3
"""Verify pinned donor source/receipt identity, not a second kernel replay."""
import hashlib
import json
import subprocess

BASE='45ce40323324dbb3897467e97e394b13cbe824d3'
PREFIX='n1/research/'
ROOT='overlap_lattice_links_20270101/'
PINS={
ROOT+'LatticeLinks/Support.lean':'c51fab6a28f146557f9df5c386eab957e70536c2',
ROOT+'LatticeLinks/Trace.lean':'4095b6ca86bf298561974e85179794653f400f18',
ROOT+'LatticeLinks/Density.lean':'0f3d2097975667a2750084d568b5b7767602e52e',
ROOT+'RECEIPT.md':'be2eec04ed6a1d8c40ee2688db8419369b7fe8b8',
ROOT+'VERIFIED.txt':'0c0328aadd9a277aaa9fad71896e379353ae7b47',
ROOT+'axioms.json':'9d249ff8d6a7574092ece6c808ec5714b0f78743',
'overlap_index_transport_20270101/IndexTransport/Identity.lean':'f047b3aad2c51108e129a28a472b0e2fbf0fae3e',
'overlap_index_transport_20270101/IndexTransport/Spin.lean':'e0270e00d9b6d687878a95945dafc2ce5676a8ca',
'mass_gap_u02_finite_measure_20261228/ChiralModes.lean':'911c5735ecfdba53281b932c9383d2034e7004a9',
'mass_gap_u02_finite_measure_20261228/OverlapIndex.lean':'cca5401c957699e572a805a701c7e94302e058e6',
'mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean':'9287938d111acdb9cd5f71a1e66870e27af6f243',
'overlap_actual_source_20261231/occupied-reference/src/XuGap/ActualFiniteSU2OverlapU01.lean':'387f776c46101b6a23d1dc074ed084261e0468b5',
}

def get(path):
    content=subprocess.check_output(['git','show',f'{BASE}:{PREFIX}{path}'])
    ident=hashlib.sha1(b'blob '+str(len(content)).encode()+b'\x00'+content).hexdigest()
    assert ident==PINS[path], (path,ident)
    return content

D={p:get(p) for p in PINS}
a=D['mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean']
b=D['overlap_actual_source_20261231/occupied-reference/src/XuGap/ActualFiniteSU2OverlapU01.lean']
assert a.replace(b'import Mathlib.Analysis.Matrix\n',b'')==b
for expr in [b'FixedRegulator.actualD',b'fixed_massless_literal',b'(1/2:\xe2\x84\x82)',b'spinSeam',b'originalDenominator',b'gaugeDensity \xce\xb2 U',b'orderedWord']:
    assert expr in a,expr
support=D[ROOT+'LatticeLinks/Support.lean']
assert b'IndexFour.four_dvd_index_of_refined r U h (physical_tower r U h)' in support
assert b'tower _ _ (support_defect r.beta U h)' in support
assert b'actual_plaquette_admitted' in support
spin=D['overlap_index_transport_20270101/IndexTransport/Spin.lean']
assert b'kernel U (fun _ => true) = wilsonH U' in spin
identity=D['overlap_index_transport_20270101/IndexTransport/Identity.lean']
assert b'indexValue r V' in identity and b'exact_trace' in identity
axioms=json.loads(D[ROOT+'axioms.json'])
for k in ['LatticeLinks.four','LatticeLinks.trace_eight','LatticeLinks.density_invariant']:
    assert set(axioms[k])=={'propext','Classical.choice','Quot.sound'},k
verified=D[ROOT+'VERIFIED.txt']
assert b'kernel accepted 81 roots' in verified
assert b'PASS 19 modules with identical sources, objects and reports' in verified

# Finite arithmetic consequence of exact kernel saturation: this is not a gauge test.
cases=0
for nplus in range(0,14,2):
    for nminus in range(0,14,2):
        nu=nplus-nminus
        if nu%4: continue
        for Q in range(-14,15):
            for pplus in range(7):
                for pminus in range(7):
                    if Q+2*(pplus-pminus)!=nu: continue
                    assert not Q%2
                    assert (pplus+pminus-Q//2)%2==0
                    if Q%4==2: assert pplus+pminus>0 and (pplus+pminus)%2==1
                    cases+=1
print(f'PASS {len(D)} exact pinned Git blobs; import-only change; three standard-axiom reports; original separate replay receipt; {cases} charge parity cases.')
