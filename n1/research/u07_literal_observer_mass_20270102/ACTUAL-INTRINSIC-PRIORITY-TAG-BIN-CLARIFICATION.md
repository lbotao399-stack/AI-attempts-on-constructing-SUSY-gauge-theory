# Actual priority selection includes transformed minimum record bins

This supplements ACTUAL-INTRINSIC-LOCAL-OPTION-MEASURABILITY.md. The original physical priority is not merely a raw site comparison: it also selects repair records using the transformed minimum. The finite-range source proof covers this actual additional use explicitly.

Pinned original main 45ce403:
n1/research/native_referee_source_packet116_20261230/portable-actual-repair-component-instruction-generator432/OriginalActualRepairPriorityLaw851.lean
OriginalActualRepairPrioritySelection851.lean
OriginalActualRepairTagDraw851.lean (same directory).

For a chosen nonempty actual component with m+1 sites, chosenMin(σ) is the literal first minimum, with exact fibre specified by weak σ_i<=σ_j for all j and strict σ_i<σ_j for smaller indices j. Existing chosenMinMeasurable verifies its Borel property, actualAllPriorityTiesNull proves the exceptional tie event null; the actual first tie rule is still retained for the pointwise every-frame integrability theorem.

The original cdf(m,t)=1−(1−t)^(m+1) is continuous, and minPriority over the finite real cube is continuous. Each actual repair record bin is the event a< cdf(m,minPriority(σ)) <= b, intersected with the literal priority cube, hence Borel. Existing actualRecordBin proves exactly probability b−a, not an independent new uniform draw. For each fixed priority vector, chosenMin selects the actual site whose original independent finite symmetry tag is read; actualSelectedSymmetry verifies the corresponding original uniform tag sum. In the new local compiler all these selections are actual finite instruction/owner/word labels. After fixed UF, frames, colors, finite marks and tags, continuous priority affects the numerical Gaussian coefficient only through the finite selected min/record/order branch; the transformed value itself is not inserted as a coefficient. Therefore the same finite-range Borel priority integrability proof survives the original record-bin transform. No conditioning on the selected tag or missing zero-weight branch, no new probability law. Full frame/UF and Gaussian absolute integrability remain actual source obligations.
