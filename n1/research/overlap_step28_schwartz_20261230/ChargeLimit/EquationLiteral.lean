import ChargeLimit.EquationParity
import ChargeLimit.EquationLink
import ChargeLimit.WardProduct

/-! Exact contact support on arbitrary ordered, mixed external words.
No assumption on the mixing matrix or on coincident spectator sites. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

open LatticeWard (Readable pair expect_scale expect_sum expect_sub readable readable_sum)
variable {β : ℝ} {c : SU2 → ℝ} {O A B R S : Mark N}

open ChargeLimit.Finite
variable {k : ℕ} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

lemma outgoing_fixed {x y : Lattice N} (h : x ≠ y) (i : Fin 4) (a : Fin 3)
    (t : ℝ) (U : GaugeField (N*2)) (l : Paper.Field) :
    latticeField y (flow false (coarse false x i) a t U) l = latticeField y U l := by
  have n : ∀ j k, (fineSite y + unitStep j,k) ≠ spot false (coarse false x i) :=
    fun j _ q => site_odd x y j (congrArg Prod.fst q)
  have m : ∀ j, (fineSite y,j) ≠ spot false (coarse false x i) :=
    fun _ q => h (site_injective (congrArg Prod.fst q)).symm
  cases l
  · rfl
  simp only [latticeField,fieldStrength,plaquette,flow,untouched (n _ _),untouched (m _)]

theorem letters_fixed (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Lattice N) (y : Fin k → Lattice N) (r : Bool) (h : r = true ∨ ∀ j, x ≠ y j)
    (i : Fin 4) (a : Fin 3) (t : ℝ) (U : GaugeField (N*2)) :
    letters Z l y (flow r (coarse r x i) a t U) = letters Z l y U := by
  have m : ∀ j d, latticeField (y j) (flow r (coarse r x i) a t U) d =
      latticeField (y j) U d := by
    intro j d
    cases r
    · exact outgoing_fixed (h.resolve_left (by decide) j) _ _ _ _ _
    exact incoming_fixed _ _ _ _ _ _
  simp only [letters,Finite.mixed,m]

theorem directed_fixed (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Lattice N) (y : Fin k → Lattice N) (r : Bool) (h : r = true ∨ ∀ j, x ≠ y j)
    (α : Fin 4) (U : GaugeField (N*2)) :
    directed r x α (letters Z l y) U = 0 := by
  have d (i : Fin 4) (a : Fin 3) :
      markDiff r (coarse r x i) a (letters Z l y) U = 0 :=
    diff_zero (LatticeWard.smooth_letters Z l y) (fun t => letters_fixed Z l x y r h i a t U)
  simp only [directed,d,zero_mul,smul_zero,Finset.sum_const_zero]

theorem incoming_null (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Lattice N) (y : Fin k → Lattice N) (β : ℝ) (hc : IsCutoff c) (α : Fin 4) :
    pair β c (letters Z l y) (source true β hc x α) = 0 :=
  (directed_rule true β hc (LatticeWard.smooth_letters Z l y) x α).erase
    (directed_fixed Z l x y true (.inl rfl) α)

theorem link_half (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Lattice N) (y : Fin k → Lattice N) (α : Fin 4) (U : GaugeField (N*2)) :
    linkVar x α (letters Z l y) U = (1/2:ℂ) • variation 0 x α (letters Z l y) U := by
  rw [linkVar,average,directed_fixed Z l x y true (.inl rfl),add_zero]
  simp [variation,gluinoShift,directed,Clover.ori]
  rfl

end ChargeLimit.Equation
