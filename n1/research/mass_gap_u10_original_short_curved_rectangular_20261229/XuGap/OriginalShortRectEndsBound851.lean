import XuGap.OriginalShortRectProductDiff851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped Matrix
open Matrix
variable {X F G I:Type} [PseudoMetricSpace X] [Fintype F] [Fintype G] [Fintype I]
 (xf:F→X)(xg:G→X)(xi:I→X)(ρ:ℝ)(hρ:0≤ρ)
 (C δ:ℝ)(hC:0≤C)(hδ:0≤δ)
 (B B0:Matrix F F ℂ)(K K0:Matrix F I ℂ)(T T0:Matrix G I ℂ)
 (AF AF0:Matrix I F ℂ)(AG AG0:Matrix I G ℂ)(H H0:Matrix G G ℂ)
 (hB0:originalShortWeightedRows851 xf xf ρ B0 C)(hK:originalShortWeightedRows851 xf xi ρ K C)
 (hK0:originalShortWeightedRows851 xf xi ρ K0 C)(hT0:originalShortWeightedRows851 xg xi ρ T0 C)
 (hAF:originalShortWeightedRows851 xi xf ρ AF C)(hAG:originalShortWeightedRows851 xi xg ρ AG C)
 (hAG0:originalShortWeightedRows851 xi xg ρ AG0 C)(hH:originalShortWeightedRows851 xg xg ρ H C)
 (hDB:originalShortWeightedRows851 xf xf ρ (B-B0) δ)
 (hDK:originalShortWeightedRows851 xf xi ρ (K-K0) δ)
 (hDT:originalShortWeightedRows851 xg xi ρ (T-T0) δ)
 (hDAF:originalShortWeightedRows851 xi xf ρ (AF-AF0) δ)
 (hDAG:originalShortWeightedRows851 xi xg ρ (AG-AG0) δ)
 (hDH:originalShortWeightedRows851 xg xg ρ (H-H0) δ)
include hρ hC hδ hB0 hK hDB hDK in
theorem originalShortBKDiff851:
    originalShortWeightedRows851 xf xi ρ (B*K-B0*K0) (2*C*δ):=by
  have hh:=originalShortRectProductDiff851 xf xf xi ρ hρ B B0 K K0 C C δ δ hC hC hδ hδ hB0 hK hDB hDK
  convert hh using 1
  ring
include hρ hC hδ hB0 hK hK0 hDB hDK hAF hDAF in
/-- Actual Rectangular(6) raw internal contraction M=B K AF, with
one actual same inverse and measured displacement factor. -/
theorem originalShortRectMDiff851:
    originalShortWeightedRows851 xf xf ρ (B*K*AF-B0*K0*AF0) (3*C^2*δ):=by
  have hd:=originalShortBKDiff851 xf xi ρ hρ C δ hC hδ B B0 K K0 hB0 hK hDB hDK
  have h0:=originalShortWeightedMul851 xf xf xi ρ hρ B0 K0 C C hB0 hK0 hC hC
  have hh:=originalShortRectProductDiff851 xf xi xf ρ hρ (B*K) (B0*K0) AF AF0 (C*C) C (2*C*δ) δ
    (by positivity) hC (by positivity) hδ h0 hAF hd hDAF
  convert hh using 1
  ring
include hρ hC hδ hB0 hK hK0 hDB hDK hAG hAG0 hDAG hH hDH in
/-- Actual hole end Eh=B K AG H; fixed coarse projection H included
in the perturbation rather than held artificially constant. -/
theorem originalShortRectEhDiff851:
    originalShortWeightedRows851 xf xg ρ (B*K*AG*H-B0*K0*AG0*H0) (4*C^3*δ):=by
  have hd:=originalShortBKDiff851 xf xi ρ hρ C δ hC hδ B B0 K K0 hB0 hK hDB hDK
  have h0:=originalShortWeightedMul851 xf xf xi ρ hρ B0 K0 C C hB0 hK0 hC hC
  have h1:=originalShortRectProductDiff851 xf xi xg ρ hρ (B*K) (B0*K0) AG AG0 (C*C) C (2*C*δ) δ
    (by positivity) hC (by positivity) hδ h0 hAG hd hDAG
  have h2:=originalShortWeightedMul851 xf xi xg ρ hρ (B0*K0) AG0 (C*C) C h0 hAG0 (by positivity) hC
  have hh:=originalShortRectProductDiff851 xf xg xg ρ hρ (B*K*AG) (B0*K0*AG0) H H0 ((C*C)*C) C
    (2*C*δ*C+C*C*δ) δ (by positivity) hC (by positivity) hδ h2 hH h1 hDH
  convert hh using 1
  ring
include hρ hC hδ hT0 hAF hDT hDAF in
/-- Actual adjoint particle end Ep†=T AF from the same selected T row. -/
theorem originalShortRectEpDiff851:
    originalShortWeightedRows851 xg xf ρ (T*AF-T0*AF0) (2*C*δ):=by
  have hh:=originalShortRectProductDiff851 xg xi xf ρ hρ T T0 AF AF0 C C δ δ hC hC hδ hδ hT0 hAF hDT hDAF
  convert hh using 1
  ring
#print axioms originalShortRectMDiff851
#print axioms originalShortRectEhDiff851
#print axioms originalShortRectEpDiff851
end
end XuGap.NativeSchwartz
