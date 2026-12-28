import XuGap.UnitMeasure

/-!
# Before choosing the Fourier test, one gradient for the entire circle

The spinor indexing the component and the spinor describing its physical
momentum are distinguished. For the second Weyl frame they are conjugates.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

open Real
variable {O V : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H} {Ω : H} {E s t : ℝ}
    {T : ShellTranslations S.interiorCut Ω}
    {u : WeylPair} {w v : Momentum} {c : ℂ} {R : ℝ}
    {Q : ℝ → H →L[ℂ] H} {M : ℝ → ℝ → H →L[ℂ] H}
    {W : ℝ → H →L[ℂ] H} {χ : CompactTransfer}
    {J : Momentum ≃ₗᵢ[ℝ] Momentum}

variable {A : CompressedSpinor H} {z : WeylPair}

structure CirclePrimitive (O H : Type) [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  B : ℝ → WeylPair →ₗ[ℂ] (H →L[ℂ] H)
  g : ℝ → RayGradient O (H →L[ℂ] H) WeylPair
  N : ℝ → WeylPair → ℝ → H →L[ℂ] H
  limit : ∀ E, 0 < E → E ≤ 1 → ∀ y, RayLimit (log E⁻¹) (fun j t => (g E).word j t y) (N E y)

def CirclePrimitive.total (p : CirclePrimitive O H) :
    WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H := RayGradient.total p.B p.limit

structure UnfilteredRay (O V : Type) [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (S : JointSpectrum H)
    (T : ShellTranslations S.interiorCut Ω) (A : CompressedSpinor H) (c : ℂ)
    (w : Momentum) (p : CirclePrimitive O H) (z u : WeylPair)
    (Q : ℝ → H →L[ℂ] H) where
  M : ℝ → ℝ → H →L[ℂ] H
  W : ℝ → H →L[ℂ] H
  Z : ℝ → H →L[ℂ] H
  Y : ℝ → H →L[ℂ] H
  pair : PairMotion O V S u c Q M W
  site : ∀ E he hu, (p.g E).Realizes (pair.motion E he hu) (conj z)
  start : ∀ E he hu, (pair.motion E he hu).U =
    bandTranslate (rayMomentum S E u) (p.B E (conj z)) + bandAct (Q E) false (Z E) +
      bandTranslate (rayMomentum S E u) (Y E)
  plus : ∀ E he hu, (pair.motion E he hu).plus = T.shift E ((1/2:ℝ) • w) (onRay A z E)
  minus : ∀ E he hu, (pair.motion E he hu).minus = T.shift E (-((1/2:ℝ) • w)) (onRay A z E)

variable {p : CirclePrimitive O H}
    (d : UnfilteredRay O V S T A c w p z u Q)
    (hT : ∀ e x, T.shift e x = S.fullShift e (J x))
    (hq : ∀ E, 0 < E → Commute (S.cut E) (Q E) ∧ ∀ x, Commute (S.move x) (Q E))

theorem UnfilteredRay.initial (χ : CompactTransfer) (he : 0 < E) (hu : E ≤ 1) (s : ℝ) :
    (d.pair.measured hT hq χ he hu s).U =
      bandTranslate (rayMomentum S E u) (T.filterAt χ.test E s (p.B E (conj z))) +
      bandAct (Q E) false (T.filterAt χ.test E s (d.Z E)) +
      T.filterAt χ.test E s (bandTranslate (rayMomentum S E u) (d.Y E)) := by
  change T.filterAt χ.test E s (d.pair.motion E he hu).U = _
  rw [d.start,map_add,map_add,S.translation_axes J u he hT,
    S.charge_axes J he hT (hq _ he).1 (hq _ he).2]

theorem UnfilteredRay.right (χ : CompactTransfer) (he : 0 < E) (hu : E ≤ 1) (s : ℝ) :
    (d.pair.measured hT hq χ he hu s).plus =
      shellRead χ.test (s*E) (fun x => T.orbit A z E (x + (1/2:ℝ) • w)) := by
  change T.filterAt χ.test E s (d.pair.motion E he hu).plus = _
  rw [d.plus]
  exact S.shift_axes J he hT χ.test s _ _

theorem UnfilteredRay.left (χ : CompactTransfer) (he : 0 < E) (hu : E ≤ 1) (s : ℝ) :
    (d.pair.measured hT hq χ he hu s).minus =
      shellRead χ.test (s*E) (fun x => T.orbit A z E (x + -((1/2:ℝ) • w))) := by
  change T.filterAt χ.test E s (d.pair.motion E he hu).minus = _
  rw [d.minus]
  exact S.shift_axes J he hT χ.test s _ _

theorem CirclePrimitive.read (p : CirclePrimitive O H) (T : ShellTranslations S.interiorCut Ω)
    (χ : CompactTransfer) (he : 0 < E) (hu : E ≤ 1) (s : ℝ) (y : WeylPair) :
    integratedPrimitive (fun E s => (T.filterAt χ.test E s).toLinearMap.comp (p.B E))
      (fun E s z t => T.filterAt χ.test E s (p.N E z t)) E s y =
      T.read χ.test (p.total y) E s :=
  (RayGradient.measure_total (T.filterAt χ.test E s) p.B p.limit he hu y).symm

#print axioms XuGap.UnfilteredRay.initial
#print axioms XuGap.UnfilteredRay.right
#print axioms XuGap.UnfilteredRay.left
#print axioms XuGap.CirclePrimitive.read

end XuGap
