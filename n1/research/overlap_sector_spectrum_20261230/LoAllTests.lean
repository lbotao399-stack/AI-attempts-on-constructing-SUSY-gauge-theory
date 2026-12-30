import LoTwoBounds
import LoDenseTest

/-!
# Test the real first-order relation against an arbitrary Hilbert vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzRaw
namespace LorentzScalar
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {w : W} {D : Set W}

theorem all (m : Motions P) (f : Functional P K) (d : Core P D) (j : w ∈ D)
    (z : T.H) : HasDerivAt (fun s => ⟪z,discrepancy P w s⟫_ℂ) 0 0 := by
  obtain ⟨C,p,b⟩ := norm_bound m f d j
  refine dense_test d.total ?_ p b z
  rintro _ ⟨u,i,rfl⟩
  apply HasDerivAt.congr_of_eventuallyEq (d.test _ _ i j)
  filter_upwards [d.local_turn _ j] with s k
  rw [discrepancy,inner_sub_right,inner_smul_right,f.pair _ _ (d.positive _ i) (d.positive _ k)]

#print axioms LorentzScalar.all
end LorentzScalar
