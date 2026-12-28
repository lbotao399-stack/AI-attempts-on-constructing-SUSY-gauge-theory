import XuGap.PhysicalStress
import XuGap.HookStress

/-!
# The Cartesian hook components have canonical even point names
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}
variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hl : l = Complex.I ∨ l = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))


theorem PointMultiplet.even_hook (F : PointMultiplet Z.fields.susy V τ)
    (U : SpinStress V) (hU : ∀ x y, SingleParity F false (U x y)) (κ : ℝ) (l : ℂ)
    (i j k : HookIdx) : SingleParity F false (cartesian (F.tensor U κ l) i j k) := by
  intro t
  let L := F.smear t true
  have st : tensorMap L (F.rightHook.stress U) = 0 := by
    funext x y z
    exact (hU y z).deriv x.1 x.2 t
  have ax : tensorMap L F.rightHook.axial = 0 := by
    funext x y z
    exact ((F.current_parity z.1 z.2).deriv y.1 y.2).deriv x.1 x.2 t
  apply cartesian_zero
  intro x y z
  change tensorMap L (hookProject (F.rawTensor U κ l)) x y z = 0
  rw [hookProject_map,PointMultiplet.rawTensor,hookRaw_map,st,ax]
  simp [hookProject,hookSkew,spinTrace,hookRaw,hookStar,hookExterior]

def MultipletChart.hookNames (U : SpinStress V) (κ : ℝ) (l : ℂ) (p : TripleIndex) : ι :=
  C.label false (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2)

theorem MultipletChart.names_even (hv : SingleParity F false v) :
    C.represents (C.label false v) v := by
  intro g hg
  have e (t) : F.smear t true v = 0 := hv t
  have z : C.readTest true g v = 0 := by
    simp only [readTest,LinearMap.add_apply,LinearMap.smul_apply,e,smul_zero,add_zero]
  rw [z,add_zero]
  exact C.sample g hg false v

theorem MultipletChart.names_hook (U : SpinStress V)
    (hU : ∀ x y, SingleParity F false (U x y)) (κ : ℝ) (l : ℂ) (p : TripleIndex) :
    C.represents (C.hookNames U κ l p)
      (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2) :=
  C.names_even (F.even_hook U hU κ l p.1 p.2.1 p.2.2)

#print axioms XuGap.PointMultiplet.even_hook
#print axioms XuGap.MultipletChart.names_even
#print axioms XuGap.MultipletChart.names_hook

end XuGap
