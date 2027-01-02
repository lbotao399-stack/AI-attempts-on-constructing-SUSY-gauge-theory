import SelectedSector.Undotted
import XuGap.PhysicalQuartic
import XuGap.ExtremalSpan
import XuGap.FiniteSpinOrbit

/-! One physical column generates the spinor orbit. The current and
the exceptional tensor are read only on the orbit of their initial
components. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1500000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable (M : Motion Z)
variable [MeasurableSpace L] (B : SpinKinematics Z.action)

omit [MeasurableSpace L] [AddCommGroup W] [Module ℂ W] in
theorem complement (u : WeylPair) (h : u ≠ 0) :
    ∃ v : WeylPair, u 0 * v 1 - v 0 * u 1 = 1 := by
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := fun e => h (by funext i; fin_cases i; exact h₀; exact e)
    refine ⟨![-(u 1)⁻¹,0],?_⟩
    simp [h₁]
  · refine ⟨![0,(u 0)⁻¹],?_⟩
    simp [h₀]

omit [AddCommGroup W] [Module ℂ W] in
theorem first (u : WeylPair) (h : u ≠ 0) : ∃ g, B.matrix g (spinUnit 0) = u := by
  obtain ⟨v,hv⟩ := complement u h
  let T : Module.End ℂ WeylPair := spinColumn ![u,v]
  have e : T (spinUnit 0) = u := spinColumn_unit ![u,v] 0
  have k : T (spinUnit 1) = v := spinColumn_unit ![u,v] 1
  obtain ⟨g,hg⟩ := B.full T (by rw [unitSpin,e,k,hv])
  exact ⟨g,by rw [hg,e]⟩

def Current.axial (J : Current Q bar s) : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] W :=
  spinColumn (fun i => spinColumn (J.J i))

/-- The hypotheses involve only the original physical action on W.
The scalar and tensor expansion refer to the same group element. -/
structure Orbit (J : Current Q bar s) (M : Motion Z) (B : SpinKinematics Z.action) where
  spin : B.matrix M.z = -1
  firstBar : ∀ g w, M.a g (bar 0 w) =
    spinEval (conj (B.matrix g (spinUnit 0))) bar (M.a g w)
  current : ∀ g, M.a g (J.J 0 0) =
    J.axial (B.matrix g (spinUnit 0)) (conj (B.matrix g (spinUnit 0)))
  R : SpinSlots 1 5 →ₗ[ℂ] W
  orbit : ∀ g, M.a g J.B = R (dottedQuartic (B.matrix g (spinUnit 0)))
  fixed : ∀ g, M.a g s = s
  tensor : ∀ v, ∃ (n : ℕ) (w : Fin n → List SpinEntry) (a : Fin n → W),
    ∀ g, M.a g v = ∑ i, spinMonomial (B.matrix g) (w i) • a i

variable {B M} (O : Orbit J M B)

theorem Orbit.base : O.R (dottedQuartic (spinUnit 0)) = J.B := by
  simpa using (O.orbit 1).symm

theorem Orbit.quartic (g : L) (u : WeylPair) :
    M.a g (O.R (dottedQuartic u)) = O.R (dottedQuartic (B.matrix g u)) := by
  by_cases h : u = 0
  · have e : dottedQuartic 0 = 0 := by
      have e := dottedQuartic_scale 0 (spinUnit 0)
      simpa using e
    simp [h,e]
  obtain ⟨k,rfl⟩ := first B u h
  rw [←O.orbit,←Module.End.mul_apply,←map_mul,O.orbit,map_mul,Module.End.mul_apply]

include O in
theorem Orbit.dotted_diag (g : L) (u : WeylPair) (w : W) :
    M.a g (spinEval (conj u) bar w) =
      spinEval (conj (B.matrix g u)) bar (M.a g w) := by
  by_cases h : u = 0
  · simp [h,spinEval]
  obtain ⟨k,rfl⟩ := first B u h
  obtain ⟨v,rfl⟩ : ∃ v, w = M.a k v := by
    refine ⟨M.a k⁻¹ w,?_⟩
    rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  rw [←O.firstBar,←Module.End.mul_apply,←map_mul,O.firstBar,map_mul,map_mul,
    Module.End.mul_apply,Module.End.mul_apply]

include O in
theorem Orbit.dotted : M.dotted B bar := by
  intro g x w
  simpa only [starRingEnd_self_apply] using O.dotted_diag g (conj x) w

include O in
theorem Orbit.diagonal (g : L) (u : WeylPair) :
    M.a g (J.axial u (conj u)) =
      J.axial (B.matrix g u) (conj (B.matrix g u)) := by
  by_cases h : u = 0
  · simp [h]
  obtain ⟨k,rfl⟩ := first B u h
  rw [←O.current,←Module.End.mul_apply,←map_mul,O.current,map_mul,Module.End.mul_apply]

include O in
theorem Orbit.axial (g : L) (x y : WeylPair) :
    M.a g (J.axial x y) = J.axial (B.matrix g x) (dottedMap (B.matrix g) y) := by
  let E : (WeylPair →ₗ[ℂ] W) →ₗ[ℂ] WeylPair →ₗ[ℂ] W :=
    { toFun := fun t => (M.a g).comp t
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let T : (WeylPair →ₗ[ℂ] W) →ₗ[ℂ] WeylPair →ₗ[ℂ] W :=
    { toFun := fun t => t.comp (dottedMap (B.matrix g))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply spinBilinear_ext (E.comp J.axial) (T.comp (J.axial.comp (B.matrix g))) _ x y
  intro u
  change M.a g (J.axial u (conj u)) =
    J.axial (B.matrix g u) (dottedMap (B.matrix g) (conj u))
  simp only [dottedMap,LinearMap.coe_mk,AddHom.coe_mk,starRingEnd_self_apply,O.diagonal]

#print axioms XuGap.SelectedSector.complement
#print axioms XuGap.SelectedSector.first
#print axioms XuGap.SelectedSector.Current.axial
#print axioms XuGap.SelectedSector.Orbit
#print axioms XuGap.SelectedSector.Orbit.base
#print axioms XuGap.SelectedSector.Orbit.quartic
#print axioms XuGap.SelectedSector.Orbit.dotted_diag
#print axioms XuGap.SelectedSector.Orbit.dotted
#print axioms XuGap.SelectedSector.Orbit.diagonal
#print axioms XuGap.SelectedSector.Orbit.axial
end XuGap.SelectedSector
