import ExactContacts.VacuumTilt

/-!
# One lower bound for the unnormalized weights of A and P
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

theorem vacuum_floor :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ P : Bool,
        scale b.n β * c^(b.n^4) ≤ mass P b.n β := by
  obtain ⟨a,p,u⟩ := ap_floor
  obtain ⟨d,v,N,h⟩ := p_floor
  refine ⟨min a d,lt_min p v,N,?_⟩
  intro b j β w k P
  have t := (scale_pos b.n w).le
  cases P
  · apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min p.le v.le) (min_le_left _ _) _) t).trans
    rw [scale,mul_right_comm]
    exact u b β (Real.sqrt (β+1)) w (Real.one_le_sqrt.mpr (by linarith))
      (by rw [Real.sq_sqrt (by positivity)]; linarith)
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_min p.le v.le) (min_le_right _ _) _) t).trans
  rw [scale,mul_right_comm]
  exact h b j β w k

variable {q d r B : ℝ} {s : Set (Config n)}

omit [NeZero n] in
theorem pay (p : 0 < q) (u : 0 < B)
    (f : scale n β*c^(n^4) ≤ d)
    (g : r ≤ scale n β*(q*c/B)^(n^4)) :
    B^(n^4)*r ≤ q^(n^4)*d := by
  calc
    _ ≤ B^(n^4)*(scale n β*(q*c/B)^(n^4)) := by gcongr
    _ = q^(n^4)*(scale n β*c^(n^4)) := by
      rw [div_pow,mul_pow]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f (by positivity)

theorem absolute_payment (P : Bool) (p : 0 < q) (u : 0 < B)
    (f : scale n β*c^(n^4) ≤ d)
    (g : (∫ U in s, bare P β U ∂linkMeasure n) ≤ scale n β*(q*c/B)^(n^4))
    {F : Config n → ℝ} (i : IntegrableOn F s (linkMeasure n))
    (z : ∀ U, F U ≤ B^(n^4)*bare P β U) :
    (∫ U in s, F U ∂linkMeasure n) ≤ q^(n^4)*d := by
  apply (setIntegral_mono_ae i ((bare_int _ _).const_mul (B^(n^4))).integrableOn
    (.of_forall z)).trans
  rw [integral_const_mul]
  exact pay p u f g

end ExactContacts.Curvature
