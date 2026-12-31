import ChargeLimit.TubeFunction

/-! Elementary geometry of the open tube and its recession directions.
All signs here refer to the imaginary coordinates in Paper.tube. -/
noncomputable section
open Paper Filter Set Complex
open scoped Topology
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {z w : ComplexPoints k}

lemma strict_iff {v : X} : strictFuture v ↔ ‖spacePart v‖ < v 3 := by
  refine ⟨strictFuture.gap,fun h => ?_⟩
  have hp := (norm_nonneg _).trans_lt h
  exact ⟨hp,by rw [space_sq]; exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hp.le).mpr h)⟩

lemma weak_iff {v : X} : weakFuture v ↔ ‖spacePart v‖ ≤ v 3 := by
  refine ⟨weakFuture.bound,fun h => ?_⟩
  have hp := (norm_nonneg _).trans h
  exact ⟨hp,by rw [space_sq]; exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hp).mpr h)⟩

lemma tube_iff : z ∈ tube k ↔
    ∀ i j, i < j → strictFuture (imaginary z j - imaginary z i) := by
  refine ⟨imaginary_diff,fun h i j hij => ?_⟩
  obtain ⟨ht,hp⟩ := h i j hij
  constructor
  · change 0 < (z j 3).im - (z i 3).im at ht
    rw [Complex.sub_im]
    exact sub_neg.mpr (sub_pos.mp ht)
  refine hp.trans_eq ?_
  unfold lorentzForm
  refine Finset.sum_congr rfl fun μ _ => ?_
  change metric μ * ((z j μ).im - (z i μ).im) * ((z j μ).im - (z i μ).im) = _
  simp only [Complex.sub_im]
  ring

lemma future_add {v u : X} (hv : strictFuture v) (hu : weakFuture u) :
    strictFuture (v+u) :=
  strict_iff.mpr ((norm_add_le (spacePart v) (spacePart u)).trans_lt
    (add_lt_add_of_lt_of_le hv.gap hu.bound))

lemma future_scale {v : X} (hv : strictFuture v) {c : ℝ} (hc : 0 < c) :
    strictFuture (c • v) := by
  apply strict_iff.mpr
  change ‖c • spacePart v‖ < c * v 3
  rw [norm_smul,Real.norm_of_nonneg hc.le]
  exact mul_lt_mul_of_pos_left hv.gap hc

theorem convex_tube (k : ℕ) : Convex ℝ (tube k) := by
  intro z hz w hw a b ha hb he
  rcases ha.eq_or_lt with ha|ha
  · subst a
    simpa [show b = 1 by simpa using he] using hw
  apply tube_iff.mpr
  intro i j hij
  have hd : imaginary (a • z + b • w) j - imaginary (a • z + b • w) i =
      a • (imaginary z j - imaginary z i) + b • (imaginary w j - imaginary w i) := by
    ext μ
    simp only [imaginary,PiLp.toLp_apply,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,
      Pi.add_apply,Pi.smul_apply,Complex.add_im,Complex.real_smul,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,smul_eq_mul]
    ring
  rw [hd]
  exact future_add (future_scale (imaginary_diff hz _ _ hij) ha)
    (weak_closed_smul (weak_iff.mpr (imaginary_diff hw i j hij).gap.le) hb)

def forward (w : ComplexPoints k) :=
  ∀ i j, i < j → weakFuture (imaginary w j - imaginary w i)

lemma add_forward (hz : z ∈ tube k) (hw : forward w) : z + w ∈ tube k := by
  apply tube_iff.mpr
  intro i j hij
  have hd : imaginary (z+w) j - imaginary (z+w) i =
      (imaginary z j - imaginary z i) + (imaginary w j - imaginary w i) := by
    ext μ
    simp only [imaginary,PiLp.toLp_apply,PiLp.sub_apply,PiLp.add_apply,Pi.add_apply,
      Complex.add_im]
    ring
  rw [hd]
  exact future_add (imaginary_diff hz _ _ hij) (hw i j hij)

end ChargeLimit.Heat
