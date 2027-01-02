import TargetThinRows.OneLetter

/-! Pass from fixed basis tests to arbitrary varying synthesis coefficients in the original, unnormalized lattice integral. -/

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

theorem corrected_sum {C P d H K J : ℝ}
    {F : Emission (A h) (N m n)} {δ : E → ℂ}
    (reg : Registered (m := m) (n := n) t T F δ)
    {R : Fin ν → A h} {a : Fin ν → ℂ} {W : Observable (N m n)} {β : ℝ}
    (hc : IsCutoff c) (hw : Tame W) (hr : ∀ j, Tame (F.emit (R j)))
    (bound : Uniform 1 C P d H K J)
    (he : q.envelope 0 ≤ H) (hp : ∀ j, t.price h (R j) ≤ q.C (h-1))
    (ha : ‖a‖ ≤ K * ‖(t.ascend h).toContinuousLinearMap‖)
    (low : ∀ j, Lower q c β F W (t.error h (R j)) C P d H) :
    ‖latticeIntegral β c (F.ren (errorWord t R a) * W)‖ ≤
      ((ν:ℝ)*J) * q.y h ^ (-(1/20:ℝ)) * ‖vacuum (N m n) β c‖ := by
  have ht : ∀ j, Tame (F.corrected (t.error h (R j))) := fun j => tame_error reg (hr j)
  have hl : F.ren (errorWord t R a) = ∑ j, a j • F.corrected (t.error h (R j)) := by
    change F.corrected (∑ j, a j • t.error h (R j)) = _
    simp only [map_sum,map_smul]
  rw [hl,right hc ht hw]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin ν, J * q.y h ^ (-(1/20:ℝ)) * ‖vacuum (N m n) β c‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact one_letter bound he (hp j) ((norm_le_pi_norm a j).trans ha) (low j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end
end TargetThinRows

#print axioms TargetThinRows.corrected_sum
