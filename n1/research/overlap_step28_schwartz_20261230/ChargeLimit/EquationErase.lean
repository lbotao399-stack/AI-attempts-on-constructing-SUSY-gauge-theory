import ChargeLimit.EquationLiteral
import ChargeLimit.EquationShift

/-! Separate exact deletions for the spin and link equations with arbitrary
coefficients. Only the root must be disjoint from the literal external sites. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

open LatticeWard (Readable pair expect_scale expect_sum expect_sub readable readable_sum)
variable {β : ℝ} {c : SU2 → ℝ} {O A B R S : Mark N}

open ChargeLimit.Finite
variable {k : ℕ} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

lemma remote {x y : Lattice N} (h : x ≠ y) (s : Fin 4) (a : Fin 3)
    (U : GaugeField (N*2)) (l : Paper.Field) :
    Paper.deriv (x,s,a) (latticeField y U l) = 0 := by
  have u (t : Fin 4) (b : Fin 3) :
      Paper.deriv (x,s,a) (gluino (y,t,b) : Grassmann N) = 0 := by
    have d := deriv_gen (x,s,a) (y,t,b) (1 : Grassmann N)
    rw [one_mul,Paper.deriv_one,zero_mul,sub_zero,if_neg (fun q => h (congrArg Prod.fst q))] at d
    exact d
  cases l <;> simp only [latticeField,map_sub,map_nsmul,Paper.deriv_one,map_sum,map_smul,
    Paper.deriv_mul,u] <;> simp

lemma silent (Z : MatrixZ) (l : Fin k → Paper.Field)
    (h : ∀ j, x ≠ y j) (s : Fin 4) (a : Fin 3) (U : GaugeField (N*2)) :
    Paper.deriv (x,s,a) (letters Z l y U) = 0 := by
  induction k with
  | zero => simp [letters,Paper.deriv_one]
  | succ k ih =>
    rw [LatticeWard.letters_cons,Paper.deriv_mul,ih _ (fun j => h j.succ)]
    simp [Finite.mixed,remote (h 0)]

lemma link_away (Z : MatrixZ) (l : Fin k → Paper.Field)
    (h : ∀ j, x ≠ y j) (α : Fin 4) (U : GaugeField (N*2)) :
    linkVar x α (letters Z l y) U = 0 := by
  rw [linkVar,average,directed_fixed Z l x y true (.inr h),directed_fixed Z l x y false (.inr h),
    zero_add,smul_zero]

lemma spin_away (Z : MatrixZ) (l : Fin k → Paper.Field)
    (h : ∀ j, x ≠ y j) (β : ℝ) (α : Fin 4) (U : GaugeField (N*2)) :
    spinVar β x α (letters Z l y) U = 0 := by simp [spinVar,silent Z l h]

theorem separate (Z : MatrixZ) (l : Fin k → Paper.Field) (h : ∀ j, x ≠ y j)
    (β : ℝ) (hc : IsCutoff c) (α : Fin 4) :
    pair β c (letters Z l y) (linkRow β hc x α) = 0 ∧
    pair β c (letters Z l y) (spinRow β x α) = 0 :=
  ⟨(link_rule β hc (LatticeWard.smooth_letters Z l y) x α).erase (link_away Z l h α),
   (shift_rule β hc (LatticeWard.smooth_letters Z l y) x α).erase (spin_away Z l h β α)⟩

end ChargeLimit.Equation
