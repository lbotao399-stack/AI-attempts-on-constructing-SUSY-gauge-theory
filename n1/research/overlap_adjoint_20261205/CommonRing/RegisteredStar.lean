import CommonRing.RegisteredParity
import XuGap.ActualFZFromOriginalWard
import XuGap.HookPhases

/-! The only cross-tag requirement is that conjugation of the original name
is independent of the parity selector. Adjointness gives semilinearity. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2600000
set_option maxRecDepth 5400

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {G : ActualRNU18Registry J W Λ} (L : MatrixLabels G.sector)
    (tag : ∀ i, G.F.parity i = i.1)
    (same : ∀ w, (G.F.conjugate (true,w)).2 = (G.F.conjugate (false,w)).2)

def registeredStar (G : ActualRNU18Registry J W Λ) (w : W) := (G.F.conjugate (false,w)).2

include tag same in
theorem registered_conjugate (p : Bool) (w : W) :
    G.sector.fields.conjugate (p,w) = (p,registeredStar G w) := by
  apply Prod.ext
  · exact (tag _).symm.trans ((G.F.same (p,w)).trans (tag _))
  · cases p
    · rfl
    · exact same w

include tag same in
theorem registered_adjoint (f : OriginalRealCompactTest) (p : Bool) (w : W) :
    CoreAdjoint (L.smear f p w) (L.smear f p (registeredStar G w)) := by
  have h := actualRealCompactAdjoint G.sector.fields (p,w) f
  rw [registered_conjugate tag same] at h
  exact h

def registeredDagger (L : MatrixLabels G.sector) (tag : ∀ i, G.F.parity i = i.1)
    (same : ∀ w, (G.F.conjugate (true,w)).2 = (G.F.conjugate (false,w)).2) :
    W →ₛₗ[starRingEnd ℂ] W where
  toFun := registeredStar G
  map_add' x y := by
    apply sub_eq_zero.mp
    apply L.injective
    intro f p
    rw [map_sub,map_add,sub_eq_zero]
    have h := registered_adjoint L tag same f p (x+y)
    rw [map_add] at h
    exact h.unique ((registered_adjoint L tag same f p x).add (registered_adjoint L tag same f p y))
  map_smul' z x := by
    apply sub_eq_zero.mp
    apply L.injective
    intro f p
    rw [map_sub,map_smul,sub_eq_zero]
    have h := registered_adjoint L tag same f p (z • x)
    rw [map_smul] at h
    exact h.unique ((registered_adjoint L tag same f p x).factor z)

include tag same in
theorem registered_involutive (w : W) :
    registeredDagger L tag same (registeredDagger L tag same w) = w := by
  have h := G.sector.fields.involutive (false,w)
  rw [registered_conjugate tag same false w,registered_conjugate tag same] at h
  exact congrArg Prod.snd h

#print axioms XuGap.NativeSchwartz.registeredStar
#print axioms XuGap.NativeSchwartz.registered_conjugate
#print axioms XuGap.NativeSchwartz.registered_adjoint
#print axioms XuGap.NativeSchwartz.registeredDagger
#print axioms XuGap.NativeSchwartz.registered_involutive
end XuGap.NativeSchwartz
