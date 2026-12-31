import ChargeLimit.EquationAux

/-! Exact comparison with the forward equation at the same current.
The difference is supported on the external slots, even for nongraded mixtures. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

open LatticeWard (Readable pair expect_scale expect_sum expect_sub readable readable_sum)
variable {β : ℝ} {c : SU2 → ℝ} {O A B R S : Mark N}

open ChargeLimit.Finite
variable {k : ℕ} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

open LatticeWard (Current Admissible divergence flux defect)
variable {J : Current N}

theorem change (h : Smooth O) (hj : Admissible J) (u v : ℂ) (β : ℝ)
    (hc : IsCutoff c) (α : Fin 4) (f : Lattice N → ℂ) :
    sample u v β hc J α O f - defect β hc α J O f =
      ∑ x, f x * (expectation β c (variation u v β x α O) -
        expectation β c (Paper.variation β x α O)) := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [profile h hj u v β hc α f,LatticeWard.profile h hj β hc α f,add_sub_add_left_eq_sub]

theorem literal (Z : MatrixZ) (l : Fin k → Paper.Field) (y : Fin k → Lattice N)
    (u v : ℂ) (β : ℝ) (x : Lattice N) (α : Fin 4) (U : GaugeField (N*2)) :
    variation u v β x α (letters Z l y) U =
      (u/2) • Paper.variation 0 x α (letters Z l y) U + v • spinVar β x α (letters Z l y) U := by
  rw [variation,mix,link_half,smul_smul,mul_one_div]

theorem remote_forward (Z : MatrixZ) (l : Fin k → Paper.Field) (h : ∀ j, x ≠ y j)
    (β : ℝ) (α : Fin 4) : Paper.variation β x α (letters Z l y) = fun _ => 0 := by
  funext U
  have k := directed_fixed Z l x y false (.inr h) α U
  simp only [directed,Clover.ori,Bool.false_eq_true,↓reduceIte,one_smul] at k
  simp only [Paper.variation,silent Z l h,smul_zero,Finset.sum_const_zero,add_zero]
  exact k

theorem replace (hj : Admissible J) (u v : ℂ) (β : ℝ) (hc : IsCutoff c)
    (α : Fin 4) (Z : MatrixZ) (l : Fin k → Paper.Field) {f : Lattice N → ℂ}
    (hf : ∀ i, f (y i) = 0) :
    sample u v β hc J α (letters Z l y) f = defect β hc α J (letters Z l y) f := by
  rw [← sub_eq_zero,change (LatticeWard.smooth_letters Z l y) hj]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : ∀ i, x ≠ y i
  · have q : variation u v β x α (letters Z l y) = fun _ => 0 := by
      funext U
      simp [literal,spin_away Z l h,remote_forward Z l h]
    rw [q,remote_forward Z l h,sub_self,mul_zero]
  push Not at h
  obtain ⟨i,rfl⟩ := h
  rw [hf i,zero_mul]

end ChargeLimit.Equation
