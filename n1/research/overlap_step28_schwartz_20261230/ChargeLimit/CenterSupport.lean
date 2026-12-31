import ChargeLimit.CenterForm
import ChargeLimit.EquationErase

/-! Only derivatives at the actual external sites contribute, even
for arbitrary mixing, coincident external sites or a singular weight. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Finite (letters MatrixZ)
variable {k : ℕ} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}
  {U : GaugeField (N*2)}

def confined (y : Fin k → Lattice N) (X : Grassmann N) :=
  ∀ p : Component N, (∀ j, p.1 ≠ y j) → Paper.deriv p X = 0

def slots (y : Fin k → Lattice N) : Finset (Component N) :=
  Finset.univ.filter fun p => ∃ j, p.1 = y j

def outside (y : Fin k → Lattice N) (i : Component N) := ∀ j, i.1 ≠ y j

theorem word (Z : MatrixZ) (l : Fin k → Paper.Field) (y : Fin k → Lattice N)
    (U : GaugeField (N*2)) : confined y (convertRaw N (letters Z l y U)) := by
  rintro ⟨x,s,a⟩ h
  rw [convertRaw,Contact.wick_deriv,Equation.silent Z l h,map_zero]

lemma local_charge (h : i.1 ≠ p.1) : C N p i = 0 := by
  simp [C,onSpin,Ne.symm h]

lemma confined.quiet (hc : confined y X) (h : outside y i) : delta i X = 0 := by
  rw [delta_eq]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : i.1 = p.1
  · rw [hc p (fun j => hp ▸ h j),smul_zero]
  rw [local_charge hp,zero_smul]

lemma outside_iff (i : Component N) : i ∉ slots y ↔ outside y i := by
  simp [outside,slots]

theorem restricted (D : FieldOp N) (hc : confined y X) :
    external D X = ∑ p ∈ slots y, ∑ k, D p k • (Paper.deriv p X * gluino k +
      (1/2:ℂ) • delta k (Paper.deriv p X)) := by
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro p _ hp
  simp [hc p ((outside_iff p).mp hp)]

end ChargeLimit.Center
