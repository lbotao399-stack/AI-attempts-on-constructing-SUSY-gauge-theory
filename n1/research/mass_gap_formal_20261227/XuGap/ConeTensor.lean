import XuGap.ConeCharges

/-!
# Elimination of the entire null spectrum of the Cartesian tensor
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    {G : Superalgebra D} {F : PointMultiplet G V τ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum} [SigmaFinite μ] {L : Momentum → V →ₗ[ℂ] Y}
    {R : Type} [Group R] [MeasurableSpace R] [MeasurableMul₂ R] [MeasurableInv R]
    {a : SpectralOrbit R μ (axialWeight (fun k => F.axialForm (L k)))}
    [CompleteSpace H] {P B : ℝ → H →L[ℂ] H} {o : D} {r : EnergyCut (G.P 0) B}
    {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H} {E : ℝ} {j : JointInterior G r P}
    {U : SpinStress V} {κ : ℝ} {l : ℂ}
    (b : SpinCover a) (η : Measure R) [SFinite η] [η.IsMulLeftInvariant] [NeZero η]
    (c : VacuumResolution F j o X μ L)
    (ho : G.P 0 o = 0) (he : 0 < E) (hu : E ≤ 1) (d : BandActions F r X E)

include b η c ho he hu d in
theorem SpinCover.current_fixed (z : WeylPair) :
    coneRead (P E) o X E (F.rightHook.currentCurl z) = 0 ∧
    coneRead (P E) o X E (F.leftHook.currentCurl z) = 0 := by
  have h := b.derivative_curls η c.deriv z
  have h1 : coneRead (P E) o X E (F.rightHook.axialCurl z) = 0 :=
    sub_eq_zero.mpr (c.fixed he hu (h.mono fun _ ht hm => (ht hm).1)).symm
  have h2 : coneRead (P E) o X E (F.leftHook.axialCurl z) = 0 :=
    sub_eq_zero.mpr (c.fixed he hu (h.mono fun _ ht hm => (ht hm).2)).symm
  rw [(F.current_eq z).1,(F.current_eq z).2]
  constructor
  · change coneRead (P E) o X E (z 0 • F.bar 0 (F.rightHook.axialCurl z) + z 1 • F.bar 1 (F.rightHook.axialCurl z)) = 0
    rw [map_add,map_smul,map_smul,(d.preserves j he ho h1 0).2,(d.preserves j he ho h1 1).2,
      smul_zero,smul_zero,add_zero]
  change coneRead (P E) o X E (z 0 • F.Q 0 (F.leftHook.axialCurl z) + z 1 • F.Q 1 (F.leftHook.axialCurl z)) = 0
  rw [map_add,map_smul,map_smul,(d.preserves j he ho h2 0).1,(d.preserves j he ho h2 1).1,
    smul_zero,smul_zero,add_zero]

include b η c ho he hu d in
theorem SpinCover.tensor_fixed (h : StressPair F U κ) (hl : l = Complex.I ∨ l = -Complex.I)
    (i m n : Fin 4) :
    P E (X (cartesian (F.tensor U κ l) i m n) E o) =
      X (cartesian (F.tensor U κ l) i m n) E o := by
  let Z := coneRead (P E) o X E
  have f (z : WeylPair) := b.current_fixed η c ho he hu d z
  have g := h.detects hl Z
    (fun i z => (d.preserves j he ho (f z).1 i).1)
    (fun i z => (d.preserves j he ho (f z).2 i).2)
  exact (sub_eq_zero.mp (cartesian_zero Z _ g i m n)).symm

#print axioms XuGap.SpinCover.current_fixed
#print axioms XuGap.SpinCover.tensor_fixed

end XuGap
