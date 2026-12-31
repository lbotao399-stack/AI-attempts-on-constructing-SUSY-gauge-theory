import ChargeLimit.PlaquetteForm
import ChargeLimit.ContactPair

/-! Same-chirality axial contact on arbitrary sites and colors. The
sign is fixed by the original order of the Grassmann generators. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

variable {α γ : Fin 4} {cut : Lattice N} {V : GaugeField N} {j : ℤ}

def Same (α γ : Fin 4) := α.val < 2 ↔ γ.val < 2

lemma phases (h : Same α γ) (x y : Lattice N) (a b : Fin 3) :
    quarter (x,α,a) * quarter (y,γ,b) = -1 := by
  by_cases hα : α.val < 2
  · simp [quarter,chirality,hα,h.mp hα,Complex.I_mul_I]
  have hγ := mt h.mpr hα
  simp [quarter,chirality,hα,hγ,Complex.I_mul_I]

theorem generator (hr : Paper.Regular V) (hj : latticeIndex cut V = 4*j)
    (h : Same α γ) (x y : Lattice N) (a b : Fin 3) :
    reading cut V (gluino (x,α,a) * gluino (y,γ,b)) =
      if x = y ∧ a = b then -chargeConj γ α * reading cut V 1 else 0 := by
  rw [axial_pair hr hj _ _ (phases h x y a b)]
  by_cases hx : x = y <;> by_cases ha : a = b <;>
    simp [C,onSpin,Matrix.one_apply,hx,ha,eq_comm]

def letter (p : Square N) (α : Fin 4) : Paper.Field :=
  .strength p.2.val.1 p.2.val.2 α

def pair (p q : Square N) (α γ : Fin 4) (U : GaugeField (N*2)) : Grassmann N :=
  latticeField p.1 U (letter p α) * latticeField q.1 U (letter q γ)

lemma letter_field (p : Square N) (α : Fin 4) (U : GaugeField (N*2)) :
    latticeField p.1 U (letter p α) =
      ∑ a, (flux p a (retain U) : ℂ) • gluino (p.1,α,a) := by
  simp only [letter,latticeField,strength_eq U p]

end ChargeLimit.Plaquette
