import ChargeLimit.ForestMass
import ChargeLimit.WhitneyHessian
import ChargeLimit.WhitneyDown

/-! The additive real system with the exact gradient, curl, edge mass and coarse restriction. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

open Whitney (Sites Edges down grad curl edgeMass energy)
open Multiplicative (ofAdd toAdd)
variable {A B : Edges (N*2)} {p : Whitney.Scalar (N*2)}

def additive (A : Edges N) : Links N (Multiplicative ℝ) := fun e => ofAdd (A e.2 e.1)
def scalar (p : Whitney.Scalar N) (y : Lattice N) := ofAdd (p y)
def absolute (r : Multiplicative ℝ) := |r.toAdd|

theorem real_length : Length absolute := by
  constructor
  · exact fun _ => abs_nonneg _
  · exact abs_zero
  · intro g
    exact abs_neg (toAdd g)
  · intro g h
    exact abs_add_le (toAdd g) (toAdd h)
  intro g h
  rw [mul_comm h,mul_inv_cancel_right]

theorem shift (A : Edges N) (p : Whitney.Scalar N) :
    gauge (scalar p) (additive A) = additive (A-grad p) := by
  funext ⟨x,i⟩
  apply Multiplicative.toAdd.injective
  change p x + A i x + -p (x+unitStep i) = A i x - (p (x+unitStep i) - p x)
  ring

theorem project (A : Edges (N*2)) : coarse (additive A) = additive (down A) := by
  funext ⟨x,i⟩
  rw [coarse,pair,additive,additive,additive,Whitney.down_formula]
  rfl

theorem linear_square (A : Edges N) (y : Lattice N) (i j : Fin 4) :
    loop (additive A) y i j = ofAdd (curl A i j y) := by
  apply Multiplicative.toAdd.injective
  rw [Whitney.delta]
  change A i y + A j (y+unitStep i) + -(A j y + A i (y+unitStep j)) =
    (A j (y+unitStep i) - A j y) - (A i (y+unitStep j) - A i y)
  ring

theorem linear_mass (A : Edges N) : linkSq absolute (additive A) = edgeMass A := by
  simp [linkSq,absolute,additive,edgeMass,Whitney.mass]

theorem linear_energy (A : Edges N) : curvatureSq absolute (additive A) = energy A := by
  simp [curvatureSq,absolute,linear_square,energy,Whitney.action,Whitney.mass]

def TreeFixed (A : Edges (N*2)) :=
  ∀ (x : Sites N) (b : Bit) (i : Fin 4), Branch b i → A i (node x b) = 0

def Based (p : Whitney.Scalar (N*2)) := ∀ x : Sites N, p (fineSite x) = 0

lemma additive_fixed : Fixed (additive A) ↔ TreeFixed A := Iff.rfl

lemma scalar_based : Anchored (scalar p) ↔ Based p := Iff.rfl

theorem coercive (hf : TreeFixed A) :
    edgeMass A ≤ 64 * energy A + 16 * edgeMass (down A) := by
  simpa only [linear_mass,linear_energy,project] using real_length.all (additive_fixed.mpr hf)

theorem gap (hf : TreeFixed A) (hc : down A = 0) :
    edgeMass A ≤ 32 * energy A := by
  have he : coarse (additive A) = 1 := by rw [project,hc]; rfl
  simpa only [linear_mass,linear_energy] using real_length.fiber (additive_fixed.mpr hf) he

end ChargeLimit.Forest
