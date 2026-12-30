import OddClaim
import OddCompact
import OddStep

/-!
# Compact odd anticommutation on the original local span
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance VacuumBalance

theorem compact_span (s : Seed T) (d : Data T) (ht : Invariant T) (hu : UniqueLine T)
    (V W : T.L) (pV : T.par V = -V) (pW : T.par W = -W) (f g : Test)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g) (h : Spacelike f g)
    (v : T.U.smooth) (hv : v ∈ T.localVectors) :
    pair T V W f g v = 0 := by
  have m : T.localVectors ≤ LinearMap.ker (pair T V W f g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,c,rfl⟩
    exact compact_pair s d _ (word s d ht hu l c) V W pV pW f g cf cg h
  exact m hv

#print axioms OddLocal.compact_span
end OddLocal
