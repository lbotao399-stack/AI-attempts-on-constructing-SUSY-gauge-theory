import XuGap.NativeGWStableLowRank947
namespace XuGap.NativeGWInterpolatedLowRank947
noncomputable section
open scoped InnerProductSpace
open XuGap.NativeGWLowRankPair947 XuGap.NativeGWStableLowRank947 XuGap.NativeGWIndex947
variable {G:Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Primary actual low-roster rank bridge with direct continuum
interpolation upper certificate. The supplier bounds every low
native subspace in the given input chirality, not an assumed
reference spectral decomposition. -/
theorem nativeHalf_interpolated_paired_rank (P F:Submodule ℂ G)
    (T:G→G) (a c e cOpp:ℝ) (hc:0≤c) (hc1:c<1) (hcOpp:0<cOpp)
    (hgap:a+e<c)
    (LP:Submodule ℂ P) (LQ:Submodule ℂ Pᗮ) (p q:ℕ)
    (hLP:∀ u∈LP,‖T (u:G)‖≤a*‖u‖)
    (hLQ:∀ u∈LQ,‖T (u:G)‖≤a*‖u‖)
    (hLPp:p≤Module.finrank ℂ LP) (hLQq:q≤Module.finrank ℂ LQ)
    (hUpperP:∀ W:Submodule ℂ P,(∀ u∈W,‖T (u:G)‖≤(c+e)*‖u‖)→Module.finrank ℂ W≤p)
    (hUpperQ:∀ W:Submodule ℂ Pᗮ,(∀ u∈W,‖T (u:G)‖≤(c+e)*‖u‖)→Module.finrank ℂ W≤q)
    (hDiff:∀ u:G,‖nativeHalf P F u-T u‖≤e*‖u‖)
    (hOpp:∀ u:Pᗮ,cOpp*‖u‖≤‖nativeHalf P F (u:G)‖):
    Module.finrank ℂ (LinearMap.ker (nativeHalf P F))+q=p:=by
  have hp:=preferredLow_bounds P F c hc
  have hq:=oppositeLow_bounds P F c hc
  have hpr:=rank_compare_norm LP (preferredLow P F c)
    (fun u=>T (u:G)) (fun u=>nativeHalf P F (u:G)) a c e hLP hp.2
    (fun u=>by rw [norm_sub_rev];exact hDiff (u:G)) hgap
  have hqr:=rank_compare_norm LQ (oppositeLow P F c)
    (fun u=>T (u:G)) (fun u=>nativeHalf P F (u:G)) a c e hLQ hq.2
    (fun u=>by rw [norm_sub_rev];exact hDiff (u:G)) hgap
  have hpu:=hUpperP (preferredLow P F c) (fun u hu=>by
    have h1:=hp.1 u hu
    change ‖nativeHalf P F (u:G)‖≤c*‖(u:G)‖ at h1
    change ‖T (u:G)‖≤(c+e)*‖(u:G)‖
    have h2:=hDiff (u:G)
    have h3:=norm_sub_le (nativeHalf P F (u:G)) (nativeHalf P F (u:G)-T (u:G))
    rw [sub_sub_cancel] at h3
    linarith)
  have hqu:=hUpperQ (oppositeLow P F c) (fun u hu=>by
    have h1:=hq.1 u hu
    change ‖nativeHalf P F (u:G)‖≤c*‖(u:G)‖ at h1
    change ‖T (u:G)‖≤(c+e)*‖(u:G)‖
    have h2:=hDiff (u:G)
    have h3:=norm_sub_le (nativeHalf P F (u:G)) (nativeHalf P F (u:G)-T (u:G))
    rw [sub_sub_cancel] at h3
    linarith)
  exact paired_low_exact_rank P F c cOpp hc hc1 hcOpp hOpp p q
    (le_antisymm hpu (hLPp.trans hpr)) (le_antisymm hqu (hLQq.trans hqr))

end
end XuGap.NativeGWInterpolatedLowRank947
#print axioms XuGap.NativeGWInterpolatedLowRank947.nativeHalf_interpolated_paired_rank
