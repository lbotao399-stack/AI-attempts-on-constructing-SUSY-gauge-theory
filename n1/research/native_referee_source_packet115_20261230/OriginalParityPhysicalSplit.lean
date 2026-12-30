import OriginalEquivariantRightInverse
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
namespace OriginalQuarter
noncomputable section
variable {G V W : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (a : G→*Module.End ℂ V) (b : G→*Module.End ℂ W)

/-- Every surjective equivariant finite-group reading has a genuinely
equivariant section, constructed at the coefficient level. In particular
taking G to be the raw parity group makes the odd/even physical and null
splits actual, with no arbitrary old representative identified. -/
theorem physical_section_exists (p : W→ₗ[ℂ] V)
    (hsurj : Function.Surjective p)
    (hp : ∀g y,p (b g y)=a g (p y)) :
    ∃s : V→ₗ[ℂ] W,(∀x,p (s x)=x) ∧
      (∀g x,s (a g x)=b g (s x)) := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hs' : ∀x,p (s x)=x := by
    intro x
    exact congrArg (fun f : V→ₗ[ℂ] V=>f x) hs
  exact ⟨reynoldsSection a b s,reynoldsSection_right_inverse a b p hp s hs',
    fun g x=>reynoldsSection_equivariant a b s g x⟩

omit [Fintype G] in
/-- Exact same physical read on the chosen section and exact zero on
the null component. This is an algebraic decomposition, not any quotient
of a separately completed Hilbert space. -/
def physicalNullCoordinates (p : W→ₗ[ℂ] V) (s : V→ₗ[ℂ] W)
    (hs : ∀x,p (s x)=x) : W≃ₗ[ℂ] (LinearMap.ker p × V) where
  toFun x := (⟨x-s (p x),by simp [hs]⟩,p x)
  invFun y := y.1.val+s y.2
  left_inv := by intro x; simp
  right_inv := by
    intro y
    have hk : p y.1.val=0 := y.1.property
    apply Prod.ext
    · apply Subtype.ext
      change (y.1.val+s y.2)-s (p (y.1.val+s y.2))=y.1.val
      simp [hk,hs]
    · change p (y.1.val+s y.2)=y.2
      simp [hk,hs]
  map_add' := by
    intro x y
    apply Prod.ext
    · apply Subtype.ext
      change x+y-s (p (x+y))= x-s (p x)+(y-s (p y))
      simp only [map_add]
      abel
    · exact map_add p x y
  map_smul' := by
    intro z x
    apply Prod.ext
    · apply Subtype.ext
      change z • x-s (p (z • x))=z • (x-s (p x))
      simp [smul_sub]
    · exact map_smul p z x

omit [Fintype G] in
theorem physicalNullCoordinates_equivariant (p : W→ₗ[ℂ] V) (s : V→ₗ[ℂ] W)
    (hs : ∀x,p (s x)=x) (hp : ∀g y,p (b g y)=a g (p y))
    (hsec : ∀g x,s (a g x)=b g (s x)) (g : G) (x : W) :
    ((physicalNullCoordinates p s hs (b g x)).1.val =
      b g ((physicalNullCoordinates p s hs x).1.val)) ∧
    ((physicalNullCoordinates p s hs (b g x)).2 =
      a g ((physicalNullCoordinates p s hs x).2)) := by
  constructor
  · change b g x-s (p (b g x))=b g (x-s (p x))
    rw [hp,hsec,map_sub]
  · exact hp g x

#print axioms physical_section_exists
#print axioms physicalNullCoordinates
#print axioms physicalNullCoordinates_equivariant
end
end OriginalQuarter
