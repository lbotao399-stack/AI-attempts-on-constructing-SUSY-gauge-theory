import XuGap.NativeGWLowRankPair947
namespace XuGap.NativeGWStableLowRank947
noncomputable section
open scoped InnerProductSpace BigOperators
open XuGap.NativeGWLowRankPair947 XuGap.NativeGWIndex947
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
 [NormedAddCommGroup F]

/-- Finite norm threshold comparison, using only the true orthogonal
projection of the same input space. No assumed chirality preservation
of the comparison operator is used. -/
theorem rank_compare_norm (L R:Submodule ℂ E) (D T:E→F) (a b e:ℝ)
    (hL:∀ u∈L,‖D u‖≤a*‖u‖)
    (hR:∀ u∈Rᗮ,b*‖u‖≤‖T u‖)
    (hDiff:∀ u,‖D u-T u‖≤e*‖u‖)
    (hgap:a+e<b):
    Module.finrank ℂ L≤Module.finrank ℂ R:=by
  let J:L→ₗ[ℂ]R:=R.orthogonalProjection.toLinearMap.comp L.subtype
  have hj:Function.Injective J:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have hu':(u:E)∈Rᗮ:=(R.orthogonalProjection_eq_zero_iff).mp (by exact hu)
    have h0:=hL u u.2
    have h1:=hR u hu'
    have h2:=hDiff u
    have h3:=norm_sub_le (D u) (D u-T u)
    rw [sub_sub_cancel] at h3
    have h5:b*‖(u:E)‖≤(a+e)*‖(u:E)‖:=by linarith
    have hn:‖(u:E)‖=0:=by
      by_contra! hz
      have hp:0<‖(u:E)‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      exact (not_le_of_gt (mul_lt_mul_of_pos_right hgap hp)) h5
    apply Subtype.ext
    exact norm_eq_zero.mp hn
  exact LinearMap.finrank_le_finrank_of_injective hj

theorem stable_low_rank (L R W:Submodule ℂ E) (D T:E→F) (a b c e:ℝ)
    (hL:∀ u∈L,‖T u‖≤a*‖u‖)
    (hR:∀ u∈Rᗮ,b*‖u‖≤‖T u‖)
    (hW:∀ u∈W,‖D u‖≤c*‖u‖)
    (hWH:∀ u∈Wᗮ,c*‖u‖≤‖D u‖)
    (hDiff:∀ u,‖D u-T u‖≤e*‖u‖)
    (hgap1:a+e<c) (hgap2:c+e<b) (r:ℕ)
    (hLr:r≤Module.finrank ℂ L) (hRr:Module.finrank ℂ R≤r):
    Module.finrank ℂ W=r:=by
  have hl:=rank_compare_norm L W T D a c e hL hWH (fun u=>by rw [norm_sub_rev];exact hDiff u) hgap1
  have hr:=rank_compare_norm W R D T c b e hW hR hDiff hgap2
  exact le_antisymm (hr.trans hRr) (hLr.trans hl)

variable {G:Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Main paired low-count route: the same actual occupied matrix
near an unperturbed reference (six/two), and a separate opposite
positive gap at the actual patch field, imply exactly their rank
difference. The reference may mix chirality in its target. -/
theorem nativeHalf_stable_paired_rank (P F:Submodule ℂ G)
    (T:G→G) (a b c e cOpp:ℝ) (hc:0≤c) (hc1:c<1) (hcOpp:0<cOpp)
    (hgap1:a+e<c) (hgap2:c+e<b)
    (LP RP:Submodule ℂ P) (LQ RQ:Submodule ℂ Pᗮ) (p q:ℕ)
    (hLP:∀ u∈LP,‖T (u:G)‖≤a*‖u‖)
    (hRP:∀ u∈RPᗮ,b*‖u‖≤‖T (u:G)‖)
    (hLQ:∀ u∈LQ,‖T (u:G)‖≤a*‖u‖)
    (hRQ:∀ u∈RQᗮ,b*‖u‖≤‖T (u:G)‖)
    (hLPp:p≤Module.finrank ℂ LP) (hRPp:Module.finrank ℂ RP≤p)
    (hLQq:q≤Module.finrank ℂ LQ) (hRQq:Module.finrank ℂ RQ≤q)
    (hDiff:∀ u:G,‖nativeHalf P F u-T u‖≤e*‖u‖)
    (hOpp:∀ u:Pᗮ,cOpp*‖u‖≤‖nativeHalf P F (u:G)‖):
    Module.finrank ℂ (LinearMap.ker (nativeHalf P F))+q=p:=by
  have hp:=preferredLow_bounds P F c hc
  have hq:=oppositeLow_bounds P F c hc
  have hpr:=stable_low_rank LP RP (preferredLow P F c) (fun u=>nativeHalf P F (u:G)) (fun u=>T (u:G))
    a b c e hLP hRP hp.1 hp.2 (fun u=>hDiff (u:G)) hgap1 hgap2 p hLPp hRPp
  have hqr:=stable_low_rank LQ RQ (oppositeLow P F c) (fun u=>nativeHalf P F (u:G)) (fun u=>T (u:G))
    a b c e hLQ hRQ hq.1 hq.2 (fun u=>hDiff (u:G)) hgap1 hgap2 q hLQq hRQq
  exact paired_low_exact_rank P F c cOpp hc hc1 hcOpp hOpp p q hpr hqr

end
end XuGap.NativeGWStableLowRank947
#print axioms XuGap.NativeGWStableLowRank947.rank_compare_norm
#print axioms XuGap.NativeGWStableLowRank947.stable_low_rank
#print axioms XuGap.NativeGWStableLowRank947.nativeHalf_stable_paired_rank