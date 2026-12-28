import XuGap.FixedCollision
import XuGap.LineFrame

/-!
# Collision expansion to the transfer estimate on a physical ray

The uncentered pair supplies the unit coefficient. The centered
line supplies the large-radius integral and the far endpoint.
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
    (C : MultipletChart Z F)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {cut : ℝ → E →L[ℂ] (H →L[ℂ] H)}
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
variable {C} {r δ : ℝ} {χ : CompactTransfer}
variable [IsTopologicalGroup Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (hc : ∀ p, Continuous fun r => Z.action.momentum r p)
    {v : ℂ} {w : Momentum} {one : V} (k : ScalarIdentity F one)
    (hnorm : C.normalizedUnit one)
    (expansion : MovingSite F x u z s (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) b)
    (line : LineFrame C x u (s-v • one) (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) b)
    (ref : InwardFrame C x u s (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) b (a₀.pointSum G))

include hc hnorm k expansion line ref in
theorem CollisionDescent.transfer (hx : x ≠ 0)
    (hw : spaceVector x = (1/2:ℝ) • w) (hz : spinRay (conj z) 0 = 1)
    (U M : WilsonWord E) (growth : PolynomialCut cut)
    (point : ∀ c, 0 < c → ∀ v, cut c (K.i v) = C.full v c)
    (hp : ∀ i, R.p i = F.rightHook.p i (conj u))
    (hq : R.q = F.rightHook.q z)
    (high : g.pointFields K.v C.full Z)
    (match_ray : ∀ᶠ t in atTop, (∑ k, U.c k t • U.O k) =
      K.i ((∑ i, u i • (a₀.U i).localSum () t) + G.U.localSum (D.ev K.w) t))
    (hu : ∀ c, 0 < c → ∀ᶠ t in atTop, cut c (U.field t) =
      C.lineW x s (F.rayCurrent u) (Real.exp (-t)) c)
    (hn : ∀ c, 0 < c → ∀ t, 0 ≤ t → cut c ((K.ray (conj u)).field t) =
      C.logN x s (F.oneForm (spaceVector x) (conj u)) c (-t))
    (hm : ∀ c, 0 < c → ∀ t, 0 ≤ t → cut c (M.field t) =
      C.logM x s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b c (-t))
    (cap : CapLift Z.action) (p : TransferPatch χ (spinRay u) r) :
    ShellEstimate J.interior (Z.fields.vacuum : H) δ (7/2) (1/2)
      (fun c t =>
        shellRead (χ.root v ((t*c) • w)).test (t*c) (Z.shell.orbit C.primary u c) -
          Z.shell.gradient (C.outside hx (expansion.fluctuation k v).scalar (K.onBands fp cut))
            (conj u) (χ.directional (spinRay u)).test c t) := by
  obtain ⟨Y⟩ := g.high_family K.v C.full hc high
  have H := a₀.unit_shell G hx M ref growth point hm cap p (δ := δ)
  refine (expansion.fluctuation k v).gradient_shell C (expansion.fluctuation k v).scalar
    (C.fluctuation k v hnorm) hw hx ref.frame.lab hz cap line.lab.scalar line.lab.current
    (line.even hx) H Y (K := K.onBands fp cut) ?_ p
  intro c h _
  exact expansion.unit_read C a₀ G hx h (cut c) U M (point c h) hp hq ref.point.1
    match_ray (hu c h) (hn c h) (hm c h)

#print axioms XuGap.CollisionDescent.transfer

end XuGap
