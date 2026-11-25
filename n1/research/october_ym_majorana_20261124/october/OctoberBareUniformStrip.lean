-- SPDX-License-Identifier: Apache-2.0
import OctoberBareCharges
import OctoberVertexCharges
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Bloch YM.Lattice YM.Wilson YM.RG YM.Precision YM.Exterior YM.Stationary YM.Laurent
open scoped BigOperators

/-- The original Wilson jar supplies a single uniform linear width and polynomial
height for its determinant over the full interval of masses and all polarizations. -/
theorem bare_uniform_strip {G : Gauge} {H : Jar G} {σ A : ℝ}
    (hσ : 0 < σ) (fees : H.fees σ A) (bare : H.grey) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ i j,
      Firm (b*μ) ((K/μ^2)^267) (starTrack (amena μ G H.cast i j)) := by
  obtain ⟨M,hm⟩ := basic_vertex_charges (F:=matina G) hσ matina_green
  obtain ⟨W,hw⟩ := basic_vertex_charges hσ fees.live
  let V := (Fintype.card (Loc G 1):ℝ)
  let D := (Fintype.card (Loc G 0):ℝ)
  let Q := ∑ i : Axis, vflux (dasher G i)
  let K := (2048:ℝ)+|M|+|W|+Q+V+D
  let δ := min (σ/4) ((1:ℝ)/2^30)
  have ds : 0 < δ := lt_min (by positivity) (by norm_num)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => flux_nonneg _
  have hV : 0 ≤ V := Nat.cast_nonneg _
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hK : 2048 ≤ K := by unfold K; linarith [abs_nonneg M,abs_nonneg W]
  have hsM : M ≤ K := by unfold K; linarith [le_abs_self M,abs_nonneg W]
  have hsW : W ≤ K := by unfold K; linarith [le_abs_self W,abs_nonneg M]
  have hsV : V ≤ K := by unfold K; linarith [abs_nonneg M,abs_nonneg W]
  have hsD : D ≤ K := by unfold K; linarith [abs_nonneg M,abs_nonneg W]
  have hsQ : Q ≤ K := by unfold K; linarith [abs_nonneg M,abs_nonneg W]
  refine ⟨δ/2,K,by positivity,by linarith,?_⟩
  intro μ hμ small
  have hxs : K ≤ K/μ^2 := le_div_self (by linarith) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left small hμ.le])
  have short : δ*μ ≤ σ/4 := (mul_le_of_le_one_right ds.le small).trans (min_le_left ..)
  have tube : δ*μ ≤ μ/2^30 := by
    calc
      _ ≤ ((1:ℝ)/2^30)*μ := mul_le_mul_of_nonneg_right (min_le_right ..) hμ.le
      _ = _ := by ring
  have dash (i : Axis) : vflux (dasher G i) ≤ K/μ^2 := by
    apply le_trans _ (hsQ.trans hxs)
    exact Finset.single_le_sum (fun j _ => flux_nonneg (dasher G j)) (Finset.mem_univ i)
  rw [show δ/2*μ=δ*μ/2 by ring]
  exact bare_amena_charge hσ fees bare hμ small (mul_pos ds hμ) (short.trans (by linarith)) tube
    (by linarith : 4 ≤ K/μ^2)
    (div_le_div_of_nonneg_right (by norm_num; exact hK) (sq_nonneg μ))
    (hm.mono short (by simpa using hsM.trans hxs)) (hw.mono short (by simpa using hsW.trans hxs))
    dash (hsV.trans hxs) (hsD.trans hxs)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_uniform_strip
