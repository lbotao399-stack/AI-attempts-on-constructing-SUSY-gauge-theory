import XuGap.Sprint04CapInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The signed tables in the pressure estimate can be obtained by
expanding arbitrary finite sums of complex minors of different orders.
An empty minor contributes one. No small-degree truncation is made. -/
noncomputable section
open scoped InnerProductSpace
open Set
namespace XuGap.Sprint04

structure MinorFamily (ι α : Type*) where
  degree : α → ℕ
  row : ∀ a, Fin (degree a) → ι
  col : ∀ a, Fin (degree a) → ι
  coeff : α → ℝ → ℂ
  smooth : ∀ a, Differentiable ℝ (coeff a)

variable {ι α E : Type*} [Fintype α] [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E)
  (F : MinorFamily ι α) (C D : Op E)

/-- The arbitrary slot i₀ is only used outside the indicated product range. -/
def expandMinors (i₀ : ι) :
    WickTable ι (Σ a, Equiv.Perm (Fin (F.degree a))) ℕ where
  terms := Finset.univ
  edges a := Finset.range (F.degree a.1)
  row a k := if h : k < F.degree a.1 then F.row a.1 (a.2 ⟨k,h⟩) else i₀
  col a k := if h : k < F.degree a.1 then F.col a.1 ⟨k,h⟩ else i₀
  coeff a x := F.coeff a.1 x * ((Equiv.Perm.sign a.2 : ℤ) : ℂ)
  smooth a _ := (F.smooth a.1).mul_const _

def minorValue (A : Op E) (x : ℝ) : ℂ :=
  ∑ a, F.coeff a x * Matrix.det
    (Matrix.of (fun i j => ⟪b (F.row a i), A (b (F.col a j))⟫_ℂ))

theorem wick_eq_minor (i₀ : ι) (x : ℝ) :
    wick b (expandMinors F i₀) C D x =
      minorValue b F (C + (x : ℂ) • (D - C)) x := by
  unfold wick minorValue
  simp only [expandMinors, Fintype.sum_sigma, Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, ← Fin.prod_univ_eq_prod_range]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [entry, Matrix.of_apply, dif_pos i.isLt, Fin.eta, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right]

theorem minor_endpoints (i₀ : ι) :
    wick b (expandMinors F i₀) C D 0 = minorValue b F C 0 ∧
    wick b (expandMinors F i₀) C D 1 = minorValue b F D 1 := by
  rw [wick_eq_minor, wick_eq_minor]
  simp

variable {n : ℕ} [CompleteSpace E] [FiniteDimensional ℂ E]
  (u : OrthonormalBasis (Slot n) ℂ E) (s : Finset (Line n))
  {W V : Op E} {c t B d : ℝ}

/-- True determinant endpoints at different occupied ranks, with a
formal affine interpolation only on the ambient covariance entries. -/
theorem minor_pressure (H : Matched u s W C V D c t B d)
    (F : MinorFamily (Slot n) α) (i₀ : Slot n) {j g : ℝ}
    (h0 : minorValue u F C 0 ≠ 0)
    (hresp : ∀ x ∈ Icc (0 : ℝ) 1, wick u (expandMinors F i₀) C D x ≠ 0 →
      ‖insertion u (expandMinors F i₀) C D x‖ ≤ j * ‖wick u (expandMinors F i₀) C D x‖ ∧
      ‖twoLeg u (expandMinors F i₀) C D x‖ ≤ g * ‖wick u (expandMinors F i₀) C D x‖) :
    (∀ x ∈ Icc (0 : ℝ) 1, minorValue u F (C + (x : ℂ) • (D - C)) x ≠ 0) ∧
    |Real.log ‖minorValue u F D 1‖ - Real.log ‖minorValue u F C 0‖| ≤
      j + defectCost c t B d * g := by
  obtain ⟨e₀, e₁⟩ := minor_endpoints u F C D i₀
  obtain ⟨hn, hb⟩ := paired_pressure u s H _ (e₀.symm ▸ h0) hresp
  rw [e₀, e₁] at hb
  exact ⟨fun x hx => by rw [← wick_eq_minor u F C D i₀]; exact hn x hx, hb⟩

end XuGap.Sprint04

#print axioms XuGap.Sprint04.wick_eq_minor
#print axioms XuGap.Sprint04.minor_endpoints
#print axioms XuGap.Sprint04.minor_pressure
