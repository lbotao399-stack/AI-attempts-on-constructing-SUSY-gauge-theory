import XuGap.HookOrientation

/-!
# From both circle estimates to every real tensor component
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}
    {P B : ℝ → H →L[ℂ] H} {o : D} {T : ShellTranslations P (o : H)}
    {r : EnergyCut (G.P 0) B} {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H}
    {A A' : CompressedSpinor H} {v : ℂ} {S κ : ℝ} {l : ℂ} {U : SpinStress V}
    {O W : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Common realizations of the two chiral sets of motion data. -/
structure TensorMotion (O W : Type) [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : PointMultiplet G V τ) (r : EnergyCut (G.P 0) B) (o : D)
    (T : ShellTranslations P (o : H)) (X : V →ₗ[ℂ] ℝ → H →L[ℂ] H)
    (A A' : CompressedSpinor H) (S : ℝ) (v : ℂ) where
  joint : JointInterior G r P
  vacuum : G.P 0 o = 0
  nonzero : v ≠ 0
  first : HookOrbit F.rightHook T X A (G.bandQ r) (-1/(2*F.cX))
  other : HookOrbit F.leftHook T.reflect X A' (G.bandBar r) (-1/(2*conj F.cX))
  rightBand : ∀ u, spinRay u 0 = 1 → T.Carries (T.orbit A u)
  leftBand : ∀ u, spinRay u 0 = 1 → T.reflect.Carries (T.reflect.orbit A' u)
  rightData : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → CircleData O W T S A v w
  leftData : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
    CircleData O W T.reflect S A' (conj v) w

variable (m : TensorMotion O W F r o T X A A' S v) (χ : CompactTransfer)
    (hc : 0 ∉ tsupport χ.f)

include m hc in
theorem TensorMotion.first_bound (i : Fin 2) (z : WeylPair) :
    ShellEstimate P o S 5 (3/2)
      (lowShell (T.read χ.test (X (F.Q i (F.rightHook.currentCurl z))))) := by
  exact m.first.action_estimate χ i z (m.joint.curl_action o m.vacuum i m.nonzero
    m.rightBand m.rightData χ hc (spinUnit 0) (spinUnit 1) z).1

include m hc in
theorem TensorMotion.other_bound (i : Fin 2) (z : WeylPair) :
    ShellEstimate P o S 5 (3/2)
      (lowShell (T.read χ.test (X (F.bar i (F.leftHook.currentCurl z))))) := by
  rw [← T.reflect_read χ]
  have k : conj v ≠ 0 := by simpa using m.nonzero
  exact m.other.action_estimate χ.reflect i z (m.joint.curl_action o m.vacuum i k
    m.leftBand m.leftData χ.reflect (CompactTransfer.reflect_away hc)
      (spinUnit 0) (spinUnit 1) z).2

include m hc in
theorem TensorMotion.component (h : StressPair F U κ) (hl : l = Complex.I ∨ l = -Complex.I)
    (x y z : SpinSlot) :
    ShellEstimate P o S 5 (3/2)
      (lowShell (T.read χ.test (X (F.tensor U κ l x y z)))) := by
  let L := (shellClass P (o : H) S 5 (3/2)).comp ((T.read χ.test).comp X)
  exact shellClass_zero_iff.mp (h.detects hl L
    (fun i u => shellClass_zero_iff.mpr (m.first_bound χ hc i u))
    (fun i u => shellClass_zero_iff.mpr (m.other_bound χ hc i u)) x y z)

#print axioms XuGap.TensorMotion.first_bound
#print axioms XuGap.TensorMotion.other_bound
#print axioms XuGap.TensorMotion.component

end XuGap
