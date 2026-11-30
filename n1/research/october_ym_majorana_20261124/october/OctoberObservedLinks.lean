-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Block

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson
open scoped BigOperators

/-- The last tagged noise restricted to an arbitrary set of observed bonds.
The other noise integrals have mass one by the translated Haar identity. -/
theorem observed_link_bounds {c f : Side} (S : StepData c f) {G : Gauge}
    (branches : S.patch.Branches S.kernel G) (β : ℝ) (hz : 0 ≤ β * S.kernel.penalty)
    (U : Config G f) (V : Config G c) (bonds : Finset (Edge (Site c))) :
    let value := ∑ t, S.likelihood U t * ∏ e ∈ bonds,
      (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V e * (S.prediction U t e)⁻¹)
    ((S.penaltyZ β G)⁻¹ * Real.exp (-(β * S.kernel.penalty) * 2)) ^ bonds.card ≤ value ∧
      value ≤ ((S.penaltyZ β G)⁻¹) ^ bonds.card := by
  let lower := (S.penaltyZ β G)⁻¹ * Real.exp (-(β * S.kernel.penalty) * 2)
  let upper := (S.penaltyZ β G)⁻¹
  have hu : 0 ≤ upper := (inv_pos.mpr (S.penaltyZ_pos β)).le
  have hl : 0 ≤ lower := mul_nonneg hu (Real.exp_pos _).le
  have weight (v : G.El) : lower ≤ upper * S.penaltyWeight β v ∧
      upper * S.penaltyWeight β v ≤ upper := by
    have hp := G.price_range v
    have ha : -(β * S.kernel.penalty) * 2 ≤ -β * S.kernel.penalty * G.price v := by
      rw [neg_mul, neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hp.2 hz)
    have hb : -β * S.kernel.penalty * G.price v ≤ 0 := by
      rw [neg_mul, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hz hp.1)
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha) hu,
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hb) hu).trans_eq (mul_one _)⟩
  have one (Q : Config G c) :
      lower ^ bonds.card ≤ ∏ e ∈ bonds, upper * S.penaltyWeight β (V e * (Q e)⁻¹) ∧
      (∏ e ∈ bonds, upper * S.penaltyWeight β (V e * (Q e)⁻¹)) ≤ upper ^ bonds.card := by
    constructor
    · simpa using (Finset.prod_le_prod (s := bonds) (f := fun _ => lower)
        (g := fun e => upper * S.penaltyWeight β (V e * (Q e)⁻¹))
        (fun _ _ => hl) (fun e _ => (weight _).1))
    · simpa using (Finset.prod_le_prod (s := bonds)
        (f := fun e => upper * S.penaltyWeight β (V e * (Q e)⁻¹)) (g := fun _ => upper)
        (fun e _ => hl.trans (weight _).1) (fun e _ => (weight _).2))
  have mass (a : ℝ) : (∑ t, S.likelihood U t * a) = a := by
    rw [← Finset.sum_mul, S.chosen branches U, one_mul]
  constructor
  · calc
      _ = ∑ t, S.likelihood U t * lower ^ bonds.card := (mass _).symm
      _ ≤ _ := Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (one (S.prediction U t)).1 (S.likelihood_pos U t)
  · calc
      _ ≤ ∑ t, S.likelihood U t * upper ^ bonds.card := Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (one (S.prediction U t)).2 (S.likelihood_pos U t)
      _ = _ := mass _

#print axioms observed_link_bounds

/-- With the final tag uniforms fixed, unchanged predictions cancel from
the likelihood ratio of a full specified outgoing field. -/
theorem localized_noise_bound {c f : Side} (S : StepData c f) {G : Gauge}
    (β : ℝ) (hz : 0 ≤ β * S.kernel.penalty) (Q Q' V : Config G c)
    (changed : Finset (Edge (Site c))) (fixed : ∀ e, e ∉ changed → Q e = Q' e) :
    S.noise β Q V ≤ Real.exp (2 * (β * S.kernel.penalty)) ^ changed.card *
      S.noise β Q' V := by
  classical
  let A := Real.exp (2 * (β * S.kernel.penalty))
  let w (q : Config G c) (e : Edge (Site c)) :=
    (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V e * (q e)⁻¹)
  have hu : 0 ≤ (S.penaltyZ β G)⁻¹ := (inv_pos.mpr (S.penaltyZ_pos β)).le
  have each (e : Edge (Site c)) : w Q e ≤ (if e ∈ changed then A else 1) * w Q' e := by
    by_cases he : e ∈ changed
    · rw [if_pos he]
      have hp := (G.price_range (V e * (Q e)⁻¹)).1
      have hp' := (G.price_range (V e * (Q' e)⁻¹)).2
      have h : S.penaltyWeight β (V e * (Q e)⁻¹) ≤ A * S.penaltyWeight β (V e * (Q' e)⁻¹) := by
        unfold StepData.penaltyWeight A
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hz hp, mul_nonneg hz (sub_nonneg.mpr hp')]
      have := mul_le_mul_of_nonneg_left h hu
      simpa [w, mul_left_comm] using this
    · simp [he, w, fixed e he]
  have prod := Finset.prod_le_prod (s := Finset.univ)
    (f := w Q) (g := fun e => (if e ∈ changed then A else 1) * w Q' e)
    (fun e _ => mul_nonneg hu (Real.exp_pos _).le) (fun e _ => each e)
  change (∏ e, w Q e) ≤ A ^ changed.card * ∏ e, w Q' e
  have count : (∏ e : Edge (Site c), if e ∈ changed then A else 1) = A ^ changed.card := by
    simp
  calc
    _ ≤ ∏ e, ((if e ∈ changed then A else 1) * w Q' e) := prod
    _ = _ := by rw [Finset.prod_mul_distrib, count]

#print axioms localized_noise_bound
end OctoberRecovery
