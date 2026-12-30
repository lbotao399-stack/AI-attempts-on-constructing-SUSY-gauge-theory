import LoAxis
import LoReverse

/-!
# A commuting action of the spin cover is trivial on the invariant subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace LorentzCorner
variable {T : Theory}

open VacuumBalance in
theorem shear_trivial {v : T.H} (r : ∀ A B : SL2, T.U.lor (A*B) v = T.U.lor (B*A) v)
    (z : ℂ) : T.U.lor (upper z) v = v ∧ T.U.lor (lower z) v = v := by
  let x := z / 3
  have d : 4*x = x + z := by unfold x;ring
  constructor
  · have h := r (upper x) diag
    rw [upper_scale,d,upper_add,mul_assoc,map_mul,map_mul] at h
    change T.U.lor (upper x) (T.U.lor diag v) = T.U.lor (upper x) (T.U.lor (upper z * diag) v) at h
    have e := (T.U.lor (upper x)).injective h
    rw [r (upper z) diag,map_mul] at e
    exact (T.U.lor diag).injective e.symm
  · have h := r (lower x) diag
    rw [lower_scale,d,lower_add,map_mul,map_mul,map_mul] at h
    change T.U.lor diag (T.U.lor (lower x) (T.U.lor (lower z) v)) = T.U.lor diag (T.U.lor (lower x) v) at h
    exact (T.U.lor (lower x)).injective ((T.U.lor diag).injective h)

theorem converse (s : Seed T) (a : Graded T) (h : Central T) : Invariant T :=
  fun _ p => of_shears (shear_trivial (abelian_action s a h p))

#print axioms LorentzCorner.shear_trivial
#print axioms LorentzCorner.converse
end LorentzCorner
