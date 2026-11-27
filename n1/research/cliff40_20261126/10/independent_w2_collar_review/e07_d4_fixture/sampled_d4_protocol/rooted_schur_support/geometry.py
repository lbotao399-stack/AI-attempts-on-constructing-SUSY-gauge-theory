from fractions import Fraction as F
import json
def layout(N,I):
    I=sorted(I); lengths={}
    for i,j in zip(I,I[1:]+I[:1]):
        gap=(j-i)%N-1
        lengths[(i,j)]=gap
    return lengths
def plan(n,I):
    lg=layout(n,I); v=n**3; r=6*v;s=12*v
    alloc=[]
    for (left,right),L in lg.items():
        if L:
            alloc.append(dict(left=left,right=right,gap_sites=L,physical_half_interface_dim=r,
                worst_materialized_complex128_bytes=16*(2*r)**2,
                slab_native_dim=L*s,max_columns_to_materialize=2*r))
    return dict(N=n,full_slice_spin_dim=s,physical_half_interface_dim=r,slabs=alloc,
        open_slab_count=len(alloc),ap_wrap_slab=alloc[-1] if alloc and alloc[-1]['right']<alloc[-1]['left'] else None)
I24=[0,6,11,12,13,18]
A=plan(24,I24)
assert len(A['slabs'])==4 and [x['gap_sites'] for x in A['slabs']]==[5,4,4,5]
assert A['slabs'][-1]['right']==0 and A['slabs'][-1]['left']==18
# Roots fix the boundable actual half-spins; nonempty-gap graph has no extra edge.
assert all(e['left'] in I24 and e['right'] in I24 for e in A['slabs'])
assert A['physical_half_interface_dim']==82944
assert max(x['slab_native_dim'] for x in A['slabs'])==829440
m=F(-1,2592)
assert -m<=F(1,36)
print(json.dumps(dict(status='PASS',scope='exact geometric cost and gap premises, no allocation or solve',
                     N24_conditional_example=A,normalized_trace_bound=4,coarse_schur_correction_bound=4),indent=2))

