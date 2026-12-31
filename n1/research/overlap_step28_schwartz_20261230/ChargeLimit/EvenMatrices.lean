import ChargeLimit.Compression

/-! Odd compact polynomials have zero compression. Thus all compressed
compact polynomials commute, including their adjoints. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} (W : SectorBase T) [FiniteDimensional ℂ (Fixed W)]
    {r : ℝ} {A B : Op T}

lemma odd_zero (ha : LocalAt T 0 r true A) : compress W A = 0 := by
  obtain ⟨D,hd,he⟩ := local_adjoint (kinBase W) ha
  have hA : LocalPoly A := ⟨_,_,ha⟩
  have hD : LocalPoly D := ⟨_,_,hd⟩
  have hc : compress W A * compress W D = -(compress W D * compress W A) := by
    rw [compress_swap W ha hd,show sign (true && true) = (-1:ℂ) from rfl]
    apply LinearMap.ext
    intro u
    rw [LinearMap.smul_apply,LinearMap.neg_apply,neg_one_smul]
  apply LinearMap.ext
  intro x
  have hh : ⟪compress W D x,compress W D x⟫_ℂ = -⟪compress W A x,compress W A x⟫_ℂ := by
    rw [compress_adj W hA hD he,← Module.End.mul_apply,hc,LinearMap.neg_apply,
      inner_neg_right,Module.End.mul_apply,← compress_adj W hD hA he.symm]
  have hn := congrArg Complex.re hh
  rw [Complex.neg_re] at hn
  change RCLike.re ⟪compress W D x,compress W D x⟫_ℂ = -RCLike.re ⟪compress W A x,compress W A x⟫_ℂ at hn
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hn
  rw [LinearMap.zero_apply]
  apply norm_eq_zero.mp
  exact sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖compress W A x‖,sq_nonneg ‖compress W D x‖])

lemma compressed_commute (ha : LocalPoly A) (hb : LocalPoly B) :
    Commute (compress W A) (compress W B) := by
  obtain ⟨p,_,hp⟩ := ha
  obtain ⟨q,_,hq⟩ := hb
  cases p
  · change compress W A * compress W B = compress W B * compress W A
    simpa only [Bool.false_and,sign,Bool.false_eq_true,if_false,one_smul] using compress_swap W hp hq
  rw [odd_zero W hp]
  exact Commute.zero_left _

end ChargeLimit.Vacua
