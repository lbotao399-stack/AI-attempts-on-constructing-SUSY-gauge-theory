import TargetThinRows.Resolution

/-! The two experiments use one normalization. Only the mixed records at the reference scale may differ. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]
    {t : Chain E A} {r : t.Rates} {q : r.Schedule}
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ} {T : Experiment X.R E}

def Uniform (ν : ℕ) (C P d H K J : ℝ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]
      {t : Chain E A} {r : t.Rates} {q : r.Schedule} {h : ℕ}
      {k : ℕ+} {c : SU2 → ℝ} {β : ℝ} {F : Emission (A h) k} {W : Observable k}
      {R : Fin ν → A h} {a : Fin ν → ℂ},
      q.envelope 0 ≤ H → (∀ j, t.price h (R j) ≤ q.C (h-1)) →
      ‖a‖ ≤ K * ‖(t.ascend h).toContinuousLinearMap‖ →
      Lower q c β F W (errorWord t R a) C P d H →
      ‖latticeIntegral β c (F.ren (errorWord t R a) * W)‖ ≤
        J * q.y h ^ (-(1/20:ℝ)) * ‖vacuum k β c‖

theorem uniform_exists {C P d H K : ℝ} (hd : 0 < d) (hh : 0 ≤ H) (hk : 0 ≤ K)
    (ν : ℕ) : ∃ J : ℝ, 0 ≤ J ∧ Uniform ν C P d H K J :=
  read_uniform hd hh hk ν

def level (ν : ℕ) (K C J : ℝ) := max ((ν:ℝ)*(K*C)) J

theorem compare {k : ℕ+} {W R G : Observable k} {β y K C P d J : ℝ}
    (ν : ℕ) (hy : 0 < y)
    (r : ‖latticeIntegral β c (R * W)‖ ≤ discount ((ν:ℝ)*(K*C)) P d y * ‖vacuum k β c‖)
    (g : ‖latticeIntegral β c (G * W)‖ ≤ J * y^(-(1/20:ℝ)) * ‖vacuum k β c‖)
    (e : ‖latticeIntegral β c (G * 1)‖ ≤ J * y^(-(1/20:ℝ)) * ‖vacuum k β c‖) :
    ‖latticeIntegral β c (R * W)‖ ≤ discount (level ν K C J) P d y * ‖vacuum k β c‖ ∧
    ‖latticeIntegral β c (G * W)‖ ≤ level ν K C J * y^(-(1/20:ℝ)) * ‖vacuum k β c‖ ∧
    ‖latticeIntegral β c G‖ ≤ level ν K C J * y^(-(1/20:ℝ)) * ‖vacuum k β c‖ := by
  have hj : J * y^(-(1/20:ℝ)) * ‖vacuum k β c‖ ≤
      level ν K C J * y^(-(1/20:ℝ)) * ‖vacuum k β c‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (norm_nonneg _)
  rw [mul_one] at e
  exact ⟨r.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg _)),
    g.trans hj,e.trans hj⟩

end
end TargetThinRows

#print axioms TargetThinRows.Uniform
#print axioms TargetThinRows.uniform_exists
#print axioms TargetThinRows.level
#print axioms TargetThinRows.compare
