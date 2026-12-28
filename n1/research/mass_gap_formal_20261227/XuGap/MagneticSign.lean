import XuGap.PairSign

/-!
# The sign of the integrated magnetic numerator

The pairing on row labels is allowed to insert a unit phase.
The sign estimate is applied before a nonnegative marginalization.
-/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {K X : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype X]
variable {I : Type} [Fintype I] [DecidableEq I]
    {s : Equiv.Perm X} {a : X → K}

def SpinPairing (J : K → K) : Prop :=
  (∀ x y, ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ) ∧ (∀ x, J (J x) = -x)

omit [Fintype X] in
theorem SpinPairing.rows {J : K → K} (g : SpinPairing J)
    (h : ∀ x, ∃ c : ℂ, ‖c‖ = 1 ∧ a (s x) = c • J (a x)) :
    PairedRows a s where
  norm x := by
    obtain ⟨c,hc,k⟩ := h x
    rw [k,norm_smul,hc,one_mul,norm_eq_sqrt_re_inner (𝕜 := ℂ),g.1,← norm_eq_sqrt_re_inner]
  orthogonal x := by
    obtain ⟨c,_,k⟩ := h x
    have u := g.1 (J (a x)) (a x)
    rw [g.2,inner_neg_left] at u
    have z : ⟪a x,J (a x)⟫_ℂ = 0 := by
      have v : (2:ℂ) * ⟪a x,J (a x)⟫_ℂ = 0 := by
        rw [two_mul,← neg_eq_iff_add_eq_zero]
        exact u
      exact (mul_eq_zero.mp v).resolve_left (by norm_num)
    rw [k,inner_smul_right,z,mul_zero]

theorem PairedRows.sum_nonneg (h : PairedRows a s) (bad : I → Finset I)
    {f : I → X → ℝ} (u : ∀ i x, 0 ≤ f i x) (e : ∀ j y, f j (s y) = f j y) :
    0 ≤ outsidePairs bad (pairMinor (boxWeight f (halfRow a)) (boxOverlap f (halfOverlap a))) :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h.minor (u i) (u j) (e j)

#print axioms XuGap.SpinPairing.rows
#print axioms XuGap.PairedRows.sum_nonneg
end XuGap
