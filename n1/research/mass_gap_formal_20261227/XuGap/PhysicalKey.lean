import XuGap.CenteredSite

/-!
# Xu §5, the key identity in one physical sector

The two-site motion, inward Wilson pairing, angular finite part and
outward integral use the same chart and the same spinors. Both summands
of the primitive are linear in the dotted component before testing it.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {x : Spatial} {u z : WeylPair} {s a d b : V} {c : ℝ}
    (C : MultipletChart Z F) (h : MovingSite F x u z s a d b)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω A B I T W ι' : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
    {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
    {R : RotationFields V} {A' : RotationTests T} {φ : T →ₗ[ℂ] V →ₗ[ℂ] W}
    {K : UnitGradient D S P E} {fp : FinitePart}
    {g : DottedFrame S (conj u) R.q} {L : PointBoost R.q} {shell : RotationShell R A' φ ι'}
    (a₀ : CollisionDescent K fp g u L shell)
    (G : AngularMotion D K.N (conj u) (R.along u) R.q)
variable {one : V} (cut : ℝ → E →L[ℂ] (H →L[ℂ] H))
    (expansion : MovingSite F x u z s (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) b)

def UnitGradient.onBands (K : UnitGradient D S P E) (fp : FinitePart)
    (cut : ℝ → E →L[ℂ] (H →L[ℂ] H)) :
    WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H :=
  LinearMap.pi fun c => (cut c).toLinearMap.comp (K.gradient fp)

include expansion in
theorem MovingSite.key (k : ScalarIdentity F one) (hunit : C.normalizedUnit one) (v : ℂ)
    (hx : x ≠ 0) (hc : 0 < c)
    (U M : WilsonWord E)
    (point : ∀ w, cut c (K.i w) = C.full w c)
    (hp : ∀ i, R.p i = F.rightHook.p i (conj u))
    (hq : R.q = F.rightHook.q z)
    (even : SingleParity F false (a₀.pointSum G))
    (match_ray : ∀ᶠ t in atTop, (∑ k, U.c k t • U.O k) =
      K.i ((∑ i, u i • (a₀.U i).localSum () t) + G.U.localSum (D.ev K.w) t))
    (hw : ∀ᶠ t in atTop, cut c (U.field t) =
      C.lineW x s (F.rayCurrent u) (Real.exp (-t)) c)
    (hn : ∀ t, 0 ≤ t → cut c ((K.ray (conj u)).field t) =
      C.logN x s (F.oneForm (spaceVector x) (conj u)) c (-t))
    (hm : ∀ t, 0 ≤ t → cut c (M.field t) =
      C.logM x s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b c (-t)) :
    v • (Z.shell.orbit C.primary u c (spaceVector x) +
        Z.shell.orbit C.primary u c (-spaceVector x)) =
      J.rayAct u c (C.outside hx (expansion.fluctuation k v).scalar
        (K.onBands fp cut) (conj u) c) +
      (bandAct (Z.spinBandBar c (conj z)) false
        (cut c (a₀.unitEven G M) + C.radialPart x (s-v • one) u b c) +
        J.rayAct u c (C.full (g.higher K.v) c) -
        C.lineW x (s-v • one) (F.rayCurrent u) c⁻¹ c) := by
  refine C.physical_identity hx (expansion.fluctuation k v).scalar
    (C.fluctuation k v hunit) (expansion.fluctuation k v) hc ?_
  exact expansion.unit_read C a₀ G hx hc (cut c) U M point hp hq even match_ray hw hn hm

#print axioms XuGap.MovingSite.key

end XuGap
