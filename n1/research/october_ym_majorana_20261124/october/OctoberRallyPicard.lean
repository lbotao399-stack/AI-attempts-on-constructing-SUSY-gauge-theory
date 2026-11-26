-- SPDX-License-Identifier: Apache-2.0
import YM.FullVolume.Amp.Sieve

set_option autoImplicit false
noncomputable section
namespace YM.FullVolume.Amp.Rally.OctoberInverse
open Filter Function
open scoped Topology NNReal

variable {n : ℕ} {A : Fin (n+1) → Type} [∀ i, NormedAddCommGroup (A i)]
  [∀ i, NormedSpace ℝ (A i)] [∀ i, CompleteSpace (A i)]
variable (K : Rally n A) {b : Beam ℝ} (hb : ∀ i, ‖b‖ ≤ lux/4*K.w i)
include hb

/-- The submitted inverse equations have a unique solution in the paid closed ball. -/
theorem payable : ∃! U : Box n A, ‖U‖ ≤ lux ∧ K.danceB b U = U := by
  let S := Metric.closedBall (0 : Box n A) lux
  let F (x : S) : S := ⟨K.danceB b x, mem_closedBall_zero_iff.mpr
    (K.danceN hb (mem_closedBall_zero_iff.mp x.property))⟩
  have contraction : ContractingWith (1/2) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact (K.danceD (mem_closedBall_zero_iff.mp x.property)
      (mem_closedBall_zero_iff.mp y.property) b).trans_eq (by norm_num)
  letI : Nonempty S := ⟨0, Metric.mem_closedBall_self tintP.2.le⟩
  letI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  let x := contraction.fixedPoint F
  refine ⟨x.val, ⟨mem_closedBall_zero_iff.mp x.property,
    congrArg Subtype.val contraction.fixedPoint_isFixedPt⟩, ?_⟩
  intro y hy
  let z : S := ⟨y, mem_closedBall_zero_iff.mpr hy.1⟩
  exact congrArg Subtype.val (contraction.fixedPoint_unique (Subtype.ext hy.2 : F z = z))

omit hb in
example : @payable = @YM.FullVolume.Amp.Rally.payable := rfl

private theorem iterate_norm {v : Box n A} (hv : ‖v‖ ≤ lux) (j : ℕ) :
    ‖(K.danceB b)^[j] v‖ ≤ lux := by
  induction j with
  | zero => exact hv
  | succ j ih => rw [Function.iterate_succ_apply']; exact K.danceN hb ih

/-- A priori error from any admissible initial series, together with the error
    certificate measured by its next actual Picard step. -/
theorem errors {U v : Box n A} (hU : ‖U‖ ≤ lux) (hfix : K.danceB b U = U)
    (hv : ‖v‖ ≤ lux) (j : ℕ) :
    ‖(K.danceB b)^[j] v-U‖ ≤ (1/2:ℝ)^j*‖v-U‖ ∧
    ‖(K.danceB b)^[j] v-U‖ ≤ 2*‖(K.danceB b)^[j] v-(K.danceB b)^[j+1] v‖ := by
  constructor
  · induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc
        _ = ‖K.danceB b ((K.danceB b)^[j] v)-K.danceB b U‖ := by rw [hfix]
        _ ≤ (1/2:ℝ)*‖(K.danceB b)^[j] v-U‖ := K.danceD (iterate_norm K hb hv j) hU b
        _ ≤ (1/2:ℝ)*((1/2:ℝ)^j*‖v-U‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring
  · let x := (K.danceB b)^[j] v
    have hs := K.danceD (iterate_norm K hb hv j) hU b
    rw [hfix] at hs
    change ‖K.danceB b x-U‖ ≤ (1/2:ℝ)*‖x-U‖ at hs
    have tri : ‖x-U‖ ≤ ‖x-K.danceB b x‖ + ‖K.danceB b x-U‖ := by
      simpa only [dist_eq_norm] using dist_triangle x (K.danceB b x) U
    rw [Function.iterate_succ_apply']
    change ‖x-U‖ ≤ 2*‖x-K.danceB b x‖
    linarith only [tri, hs]

/-- Starting at zero gives a cutoff-independent error bound and convergence
    in the original joint Beam norm. -/
theorem picard : ∃ U : Box n A, ‖U‖ ≤ lux ∧ K.danceB b U = U ∧
    Tendsto (fun j : ℕ => (K.danceB b)^[j] 0) atTop (𝓝 U) ∧
    ∀ j : ℕ, ‖(K.danceB b)^[j] 0-U‖ ≤ (1/2:ℝ)^j*lux ∧
      ‖(K.danceB b)^[j] 0-U‖ ≤ 2*‖(K.danceB b)^[j] 0-(K.danceB b)^[j+1] 0‖ := by
  obtain ⟨U, ⟨hU, hfix⟩, _⟩ := payable K hb
  have hz : ‖(0:Box n A)‖ ≤ lux := (norm_zero).trans_le tintP.2.le
  have bound (j : ℕ) : ‖(K.danceB b)^[j] 0-U‖ ≤ (1/2:ℝ)^j*lux := by
    have h := (errors K hb hU hfix hz j).1
    rw [zero_sub, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left hU (by positivity))
  refine ⟨U, hU, hfix, ?_, fun j => ⟨bound j, (errors K hb hU hfix hz j).2⟩⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hpow : Tendsto (fun j : ℕ => (1/2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact squeeze_zero (fun j => norm_nonneg _) bound (by simpa using hpow.mul_const lux)

end YM.FullVolume.Amp.Rally.OctoberInverse

#print axioms YM.FullVolume.Amp.Rally.OctoberInverse.payable
#print axioms YM.FullVolume.Amp.Rally.OctoberInverse.errors
#print axioms YM.FullVolume.Amp.Rally.OctoberInverse.picard
