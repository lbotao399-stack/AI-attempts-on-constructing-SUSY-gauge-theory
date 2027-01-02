import SelectedSector.Chart
import XuGap.ChartParity

/-! Lift the original label action, including its central element.
The physical representation on the faithful fields is not a new input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}

structure Motion (Z : ContinuumSector S L (Bool × W)) where
  a : L →* Module.End ℂ W
  z : L
  central : ∀ g, z*g = g*z
  sign : ∀ i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) →
    (Z.fields.smear (i.1,a z i.2) f).act =
      if Z.fields.parity i then -(Z.fields.smear i f).act else (Z.fields.smear i f).act
  move : ∀ g i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) →
    ∀ v : S.resolution.smooth,
    Z.action.transform g ((Z.fields.smear i f).act v) =
      (Z.fields.smear (i.1,a g i.2) (actualShapePush (Z.action.position g) f)).act
        (Z.action.transform g v)

variable (N : Laws J Z.fields) (M : Motion Z)

/-- Conjugate by the literal tag equivalence. -/
def Motion.act : L →* Module.End ℂ (N.Space Z) where
  toFun g := (N.equiv Z).symm.toLinearMap.comp ((M.a g).comp (N.equiv Z).toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro x
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp [Module.End.mul_apply]

theorem Motion.pushed (g : L) (x : N.Space Z) :
    N.equiv Z (M.act N g x) = M.a g (N.equiv Z x) :=
  (N.equiv Z).apply_symm_apply _

theorem Motion.forms (g : L) (i : Bool × W) (u v : S.resolution.smooth) :
    (Z.fields.form i).read 0 u v =
      (Z.fields.form (i.1,M.a g i.2)).read 0 (Z.action.transform g u)
        (Z.action.transform g v) := by
  simpa only [map_zero] using actualPresectorPoint_transform Z.fields Z.action
    (fun g i => (i.1,M.a g i.2)) M.move g i 0 u v

theorem Motion.point (g : L) (x : N.Space Z) :
    (N.chart Z).contravariant g x (M.act N g x) := by
  intro u v
  rw [N.forms,N.forms,M.pushed]
  exact congrArg₂ (· + ·) (M.forms g (false,N.equiv Z x) u v)
    (M.forms g (true,N.equiv Z x) u v)

theorem Motion.parity (f : OriginalRealCompactTest) (p : Bool) (x : N.Space Z) :
    (N.fields Z).smear f p (M.act N M.z x) =
      if p then -(N.fields Z).smear f p x else (N.fields Z).smear f p x := by
  rw [N.read,M.pushed,N.read]
  simpa only [N.tags.parity] using M.sign (p,N.equiv Z x) f.val f.property.1

theorem Laws.parity (p : Bool) (x : N.Space Z) (h : SingleParity (N.fields Z) p x) :
    (N.chart Z).HasParity p x :=
  MultipletChart.parity_iff.mpr ⟨h,Or.inl (N.label_parity Z p x)⟩

theorem Motion.scalar (h : ∀ g, M.a g s = s) (g : L) :
    M.act N g (N.phi Z) = N.phi Z := by
  apply (N.equiv Z).injective
  rw [M.pushed,N.phi_read,h]

section sector
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s} {U : Raw S W L}
    {Λ : Type} [MeasurableSpace Λ] {Y : Type} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] {V : JointSpectrum Y}
    {G : ContinuumFields V.resolution (Bool × W)} {C : Common V G Λ}
    (n : Laws J U.fields) (e : Eligible C S U.fields)

def Laws.motion : Motion (n.sector e) :=
  ⟨U.a,U.z,U.hz,(U.bare n.odd).centralSmear,(U.bare n.odd).transformAtom⟩

end sector

#print axioms XuGap.SelectedSector.Motion
#print axioms XuGap.SelectedSector.Motion.act
#print axioms XuGap.SelectedSector.Motion.pushed
#print axioms XuGap.SelectedSector.Motion.forms
#print axioms XuGap.SelectedSector.Motion.point
#print axioms XuGap.SelectedSector.Motion.parity
#print axioms XuGap.SelectedSector.Laws.parity
#print axioms XuGap.SelectedSector.Motion.scalar
#print axioms XuGap.SelectedSector.Laws.motion
end XuGap.SelectedSector
