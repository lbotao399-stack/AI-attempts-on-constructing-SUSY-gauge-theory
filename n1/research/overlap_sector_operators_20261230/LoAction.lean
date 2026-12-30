import LoField
import AmAction

/-!
# Lift Lorentz covariance from a polynomial orbit to the Hilbert space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum
namespace LorentzCorner
variable {T : Theory}

theorem on_fixed {X Y : Module.End ℂ T.U.smooth} {A : SL2}
    (e : lo T A * X = Y * lo T A) {v : T.U.smooth} (h : T.U.lor A v = v) :
    T.U.lor A (X v) = (Y v : T.H) := by
  have u : lo T A v = v := Subtype.ext h
  have d : lo T A (X v) = Y (lo T A v) := DFunLike.congr_fun e v
  rw [u] at d
  exact congrArg Subtype.val d

theorem action_lor (s : Seed T) (c : Covariant T) (p : Invariant T)
    {B : T.H →L[ℂ] T.H} (a : Action T B) (A : SL2) (v : T.H) :
    B (T.U.lor A v) = T.U.lor A (B v) := by
  obtain ⟨b,d,r⟩ := a
  have m : (fun w => B (T.U.lor A w)) = fun w => T.U.lor A (B w) := by
    apply maps s (by fun_prop) (by fun_prop)
    intro X h
    obtain ⟨Y,q,e⟩ := transport c A h
    rw [r X h,on_fixed e (p b d A),on_fixed e (p T.Ω s.vacuum_trans A),r Y q]
  exact congrFun m v

theorem symmetry : SymmetryClaim := by
  intro T s c p B h x A v
  rw [intertwine s h,action_lor s c p (action s h)]

#print axioms LorentzCorner.on_fixed
#print axioms LorentzCorner.action_lor
#print axioms LorentzCorner.symmetry
end LorentzCorner
