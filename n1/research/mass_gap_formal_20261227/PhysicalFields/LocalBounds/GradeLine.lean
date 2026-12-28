import LocalBounds.LineCharge

/-!
A charge variation that is represented by a label of the wrong
parity necessarily vanishes. Thus parity of the new label need not
be added to the hypothesis on the original point forms.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}

variable {q : Charges g F.grade} {a : Λ}


theorem Compose.parity_square (φ : Grading s) : φ.parityOp * φ.parityOp = 1 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  exact Subtype.ext (DFunLike.congr_fun φ.square (v:H))

theorem Compose.grade_zero {R : Type*} [Ring R] [Algebra ℂ R]
    {A Γ : R} (sq : Γ*Γ = 1) (p : Bool)
    (h : A*Γ = sign p • (Γ*A))
    (k : A*Γ = (-sign p) • (Γ*A)) : A = 0 := by
  have a : (1:ℂ) • (Γ*A) = (-1:ℂ) • (Γ*A) := by
    have hv := h.symm.trans k
    cases p
    · exact hv
    · simpa only [sign,if_true,neg_neg] using hv.symm
  have b := sub_eq_zero.mpr a
  rw [← sub_smul] at b
  have hz : Γ*A = 0 := (smul_eq_zero.mp b).resolve_left (by norm_num)
  calc
    _ = (Γ*Γ)*A := by rw [sq,one_mul]
    _ = 0 := by rw [mul_assoc,hz,mul_zero]

theorem Compose.line_super_derivative (h : rawVariations F q) (a : Λ) (z w : ℂ)
    (x : Spacetime) (f : TimeTest) (inside : ∀ t, f t ≠ 0 → x + t • basis 0 ∈ O) :
    let A := lineOperator g pos (F.point a) f x
    LinePoly F g pos O (!F.parity a) (q.realOp z w * A - sign (F.parity a) • (A * q.realOp z w)) := by
  obtain ⟨b,hb⟩ := line_charge g pos h a z w
  dsimp only
  rw [← hb x f]
  by_cases p : F.parity b = !F.parity a
  · rw [← p]
    exact .read _ _ _ inside
  have same : F.parity b = F.parity a := by
    revert p
    cases F.parity a <;> cases F.parity b <;> simp
  have k := graded_derivative (real_odd g q z w) (line_grade g pos F a x f)
  rw [← hb x f,← same] at k
  rw [grade_zero (parity_square F.grade) _ (line_grade g pos F b x f) k]
  exact .zero _

#print axioms XuGap.Compose.parity_square
#print axioms XuGap.Compose.grade_zero
#print axioms XuGap.Compose.line_super_derivative
end XuGap
