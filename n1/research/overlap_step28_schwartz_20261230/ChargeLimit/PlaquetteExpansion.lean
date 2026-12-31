import ChargeLimit.PlaquetteRows
import ChargeLimit.PlaquetteLinear
import ChargeLimit.PlaquetteScaled

/-! Reduction of a signed two-letter correlation with general allowed
rows to the twelve canonical components in each argument. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

open Ordered

variable {s : Bool} {Z : MatrixZ} {l k : Paper.Field}

def expansion (s : Bool) (t : Mode × Mode) :=
  labels t.1.1 t.2.1 (spin s t.1.2) (spin s t.2.2)

def factors (Z : MatrixZ) (l k : Paper.Field) (s : Bool) (t : Mode × Mode) :=
  coeffs Z l s t.1 * coeffs Z k s t.2

theorem combine (h : Chiral Z l s) (g : Chiral Z k s) (x : Fin 2 → Lattice N) :
    letters Z ![l,k] x =
      fun U => ∑ t, factors Z l k s t • letters 1 (expansion s t) x U := by
  funext U
  simp [letters,List.ofFn_succ,expansion,labels,identity_mixed,h.expand,g.expand]
  rw [Finset.sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum,smul_mul_smul_comm,factors]

lemma smooth_expansion (s : Bool) (t : Mode × Mode) (x : Fin 2 → Lattice N) :
    Smooth (letters 1 (expansion s t) x) := by
  rw [expansion,letters_pair]
  exact (field_smooth _ _).mul (field_smooth _ _)

theorem expectation_expansion (hc : IsCutoff c) (h : Chiral Z l s) (g : Chiral Z k s)
    (β : ℝ) (x : Fin 2 → Lattice N) :
    expectation β c (letters Z ![l,k] x) =
      ∑ t, factors Z l k s t * expectation β c (letters 1 (expansion s t) x) := by
  rw [combine h g]
  exact superpose β hc _ (fun t => smooth_expansion s t x)

theorem correlation_expansion (hc : IsCutoff c) (h : Chiral Z l s) (g : Chiral Z k s)
    (N : ℕ+) (a β : ℝ) (f : Points 2 → ℂ) :
    latticeCorrelation (N:=N) a β c Z ![l,k] f =
      ∑ t, factors Z l k s t * latticeCorrelation (N:=N) a β c 1 (expansion s t) f := by
  unfold latticeCorrelation
  conv_rhs => enter [2,t]; rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ * expectation β c (letters Z ![l,k] x) = _
  rw [expectation_expansion hc h g,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end ChargeLimit.Plaquette
