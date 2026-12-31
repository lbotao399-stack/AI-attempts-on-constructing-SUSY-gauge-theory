import TargetShortDistance.Running

/-! Recover the literal physical pair using the inverse of the full mixing matrix. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {s : Scales} (a : Running s)

/-- The normalizations are real, and the two transition matrices are conjugates. -/
def action (u : Bool) : ℂ →+* ℂ := if u then RingHom.id ℂ else starRingEnd ℂ

theorem action_real (u : Bool) (x : ℝ) : action u x = x := by
  cases u
  · exact Complex.conj_ofReal x
  · rfl

def literal (j : (Field → ℂ) →ₗ[ℂ] V) (u : Bool) (k : Fin 2) : V :=
  j (unit (.bilinear (if k = 0 then u else !u)))

def block (a : Running s) (n : ℕ) (i k : Fin 2) : ℂ :=
  (a.factor n : ℂ) * a.C n i k

def normalized (a : Running s) (j : (Field → ℂ) →ₗ[ℂ] V)
    (n : ℕ) (u : Bool) (i : Fin 2) : V :=
  ∑ k, action u (block a n i k) • literal j u k

theorem inverse_block {n : ℕ} (hb : a.β n ≠ 0) (hd : (a.C n).det ≠ 0) (k : Fin 2) :
    ∑ i, a.coeff n i * block a n i k =
    if 0 = k then (logFactor s n : ℂ) else 0 := by
  have iden : ((a.β n / logSize s n)⁻¹ : ℝ) * a.factor n = logFactor s n := by
    rw [inv_div,Running.factor,logFactor]
    field_simp
  calc
    _ = ((logFactor s n : ℝ) : ℂ) * ((a.C n)⁻¹ * (a.C n)) 0 k := by
      rw [← iden,Complex.ofReal_mul,Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold Running.coeff block
      ring
    _ = _ := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_apply]
      split <;> simp

theorem recover {n : ℕ} (h : a.β n ≠ 0 ∧ (a.C n).det ≠ 0)
    (j : (Field → ℂ) →ₗ[ℂ] V) (u : Bool) :
    ∑ i, action u (a.coeff n i) • normalized a j n u i =
      (logFactor s n : ℂ) • j (unit (.bilinear u)) := by
  unfold normalized
  simp_rw [Finset.smul_sum,smul_smul,← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,← map_sum,inverse_block a h.1 h.2]
  simp [literal,action_real]

theorem recover_left {n : ℕ} (h : a.β n ≠ 0 ∧ (a.C n).det ≠ 0)
    (j : (Field → ℂ) →ₗ[ℂ] V) :
    ∑ i, conj (a.coeff n i) • normalized a j n false i =
      (logFactor s n : ℂ) • j (unit (.bilinear false)) := recover a h j false

theorem recover_right {n : ℕ} (h : a.β n ≠ 0 ∧ (a.C n).det ≠ 0)
    (j : (Field → ℂ) →ₗ[ℂ] V) :
    ∑ i, a.coeff n i • normalized a j n true i =
      (logFactor s n : ℂ) • j (unit (.bilinear true)) := recover a h j true

end
end TargetReconstruction.ShortTest
