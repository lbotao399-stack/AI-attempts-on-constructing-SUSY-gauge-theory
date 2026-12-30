import LoOriginClaim

/-!
# A bounded family of difference quotients can be tested on a total set
-/
noncomputable section
open MeasureTheory Filter Topology Set Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzScalar
variable {T : Theory} {E : ℝ → T.H} {S : Set T.H}

theorem span_test (h : ∀ u ∈ S, HasDerivAt (fun s => ⟪u,E s⟫_ℂ) 0 0)
    (u : T.H) (g : u ∈ Submodule.span ℂ S) : HasDerivAt (fun s => ⟪u,E s⟫_ℂ) 0 0 := by
  induction g using Submodule.span_induction with
  | mem x i => exact h x i
  | zero => simpa using hasDerivAt_const (0:ℝ) (0:ℂ)
  | add x y _ _ i j => simpa only [inner_add_left,zero_add] using i.add j
  | smul z x _ i => simpa only [inner_smul_left,mul_zero] using i.const_mul (conj z)

theorem dense_test (d : Dense ((Submodule.span ℂ S) : Set T.H))
    (h : ∀ u ∈ S, HasDerivAt (fun s => ⟪u,E s⟫_ℂ) 0 0)
    {C : ℝ} (p : 0 < C) (b : ∀ᶠ s : ℝ in 𝓝 0, ‖E s - E 0‖ ≤ C * ‖s‖) (z : T.H) :
    HasDerivAt (fun s => ⟪z,E s⟫_ℂ) 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε k
  obtain ⟨u,i,j⟩ := d.exists_dist_lt z (div_pos (half_pos k) p)
  rw [dist_eq_norm,lt_div_iff₀ p] at j
  have a := (hasDerivAt_iff_isLittleO_nhds_zero.mp (span_test h u i)).bound (half_pos k)
  filter_upwards [a,b] with s hs hb
  simp only [zero_add,smul_zero,sub_zero,← inner_sub_right] at hs ⊢
  have r : ‖⟪z-u,E s-E 0⟫_ℂ‖ ≤ ε/2 * ‖s‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right j.le (norm_nonneg _)
  have g := norm_add_le ⟪z-u,E s-E 0⟫_ℂ ⟪u,E s-E 0⟫_ℂ
  rw [← inner_add_left,sub_add_cancel] at g
  exact g.trans (by linarith)

#print axioms LorentzScalar.span_test
#print axioms LorentzScalar.dense_test
end LorentzScalar
