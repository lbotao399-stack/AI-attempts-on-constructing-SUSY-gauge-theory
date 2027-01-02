import TargetThinGluino.Frame

/-! Rotation averaging and the fitted extension preserve locally finite-dimensional output on the full bare algebra. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction BareReading

open TargetBareDifferences TargetBareClover
variable {F : Seeds}

def localSpan (S : Seeds) : Prop := ∀ v : Bare, framed (fun m n => S m n v)

theorem constant_span (D : Mixing) : localSpan (fun _ _ => D) :=
  fun v => framed.const (D v)

open TargetReconstruction.BareTurned BareArray
attribute [local instance] lifts

theorem orbit_span (h : localSpan F) : localSpan (mixtures F) := by
  intro v
  simp only [mixtures, orbit_apply, rotated, LinearMap.comp_apply]
  exact (framed.sum Finset.univ
    (fun g m n => maps.t g⁻¹ (F m n (maps.t g v)))
    (fun g => (h (maps.t g v)).post (maps.t g⁻¹))).smul _

theorem complete_span (h : localSpan F) {f : ℕ → ℕ → ColumnsMap}
    (g : ∀ l : TargetLabelMotion.Index,
      framed (fun m n => f m n (Pi.single l.val 1))) :
    localSpan (fun m n => complete (orbit (F m n)) (f m n)) := by
  intro v
  simp only [complete, LinearMap.add_apply, LinearMap.comp_apply, TargetBareClover.extend,
    Fintype.linearCombination_apply]
  exact (framed.sum Finset.univ
    (fun l m n => decoder (TargetBareClover.project maps v) l • f m n (Pi.single l.val 1))
    (fun l => (g l).smul _)).add (orbit_span h _)

theorem finite_columns {f : ℕ → ℕ → ColumnsMap} (S : Finset Bare)
    (h : ∀ m n (l : TargetLabelMotion.Index),
      f m n (Pi.single l.val 1) ∈ Submodule.span ℂ (S : Set Bare))
    (l : TargetLabelMotion.Index) :
    framed (fun m n => f m n (Pi.single l.val 1)) :=
  ⟨_,Submodule.fg_span S.finite_toSet,fun m n => h m n l⟩

end
end TargetThinGluino

#print axioms TargetThinGluino.localSpan
#print axioms TargetThinGluino.constant_span
#print axioms TargetThinGluino.orbit_span
#print axioms TargetThinGluino.complete_span
#print axioms TargetThinGluino.finite_columns
