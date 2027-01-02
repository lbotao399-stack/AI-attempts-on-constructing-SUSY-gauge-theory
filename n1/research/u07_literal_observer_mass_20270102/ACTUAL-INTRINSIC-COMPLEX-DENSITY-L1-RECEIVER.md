# Actual complex density in the intrinsic Option measurable/L1 gate

Clarification to the previous intrinsic Option Borel/aux note: its displayed normalized real Gaussian formula was the **positive absolute-comparison** carrier, not the intrinsic numerical integrator's literal density. The latter directly uses the original complex partition and phase. This matters in the actual tag-by-tag L1 condition.

Actual source ActualIntrinsicTraceCoefficientIntegralJan02.lean:
actualIntrinsicTraceIntegral_readJan02 identifies output coefficient with
    ∫ weight(z,out) * actualComplexDensity(actualHeldLocalPrecision(A.w,A.rows,A.used,y), β,z) dz.
Actual precision Q=y^-1(C_I)^-1, where C_I is the single selected covariance principal restriction on this true Used. Exact original normalized kernel
    ρ_{Q,β}(z)=exp(-β z^T Q z/2)/Z_Q(β)
with actual complex partition on Re β>0. Q real SPD, no interacting partition or Pfaffian denominator. Original main 45ce403, n1/research/actual_owner_box_affected_scale_20270102/B1ActualComplexUsedMarginal/MANIFEST.md records the 11 strict native same-Gaussian modules and exact absolute ratio, partition phase, signed selected marginal. Original main n1/research/dot_actual_ratio_geometric_guard_and_native_root_reads_20270101/B1/PR2651-actual-old-signed-whole-Used-complex-Gaussian-Fock-semilinearity-dec31.md records exact same physical selected row/covariance and true complex integral.

On the genuine SPD and Re β>0 branch, the elementary finite formula is
    Z_Q(β) = (2π)^(d/2) det(Q)^(-1/2) β^(-d/2)
using the original analytic branch on the right half-plane, d=card Used. Thus actual complex density is jointly Borel with the covariance and real/complex trial coupling on this branch. Its exact modulus is
    |ρ_{Q,β}(z)| = (|β|/Re β)^(d/2) ρ_{Q,Re β}(z)
and the latter REAL probability has covariance ((Re β)Q)^-1 = y C_I/Re β. At fixed d and fixed trial β this gives a finite multiplicative constant; it is not a second independent draw, and the complex phase is never discarded from the signed coefficient. At d=0 the partition/density is 1 on the single point. This precise original real absolute comparison is sufficient to apply measurable product-density integration and the actual L1 bound. The numerical local Option itself always integrates the complex density exactly.

Consequently if a true same-stage complete joint positive source supplies tag/color/mark conditional absolute integrability of the physical weight against the actual positive real comparison, it supplies the desired tag-color-mark L1 of the signed local coefficient by the single exact factor above, no normalization of an event, and no need for an additional interacting Pfaffian lower bound. A weighted positive cap only for nonzero tag probabilities is still insufficient for the exact native admitted every-tag requirement unless all zero-weight records are explicit zero extensions or independently integrable. This clarifies the receiver, no new native replay or full actual L1 supplier.
