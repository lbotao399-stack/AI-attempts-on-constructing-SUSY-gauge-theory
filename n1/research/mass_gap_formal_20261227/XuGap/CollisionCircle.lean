import XuGap.CollisionRay

/-!
# One gradient for all normalized rays transverse to the separation

The angular mean, the linear displacement word, the cut maps and
the extension of the limit are chosen before the ray. The choice
of complementary charge and the two frames may depend on the ray.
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
    {K : UnitGradient D S P E} {fp : FinitePart} {v : ℂ} {w : Momentum} {one : V}

structure CollisionRay (T W ι' : Type) [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] (C : MultipletChart Z F)
    (K : UnitGradient D S P E) (fp : FinitePart)
    (cut : ℝ → E →L[ℂ] (H →L[ℂ] H)) (x : Spatial)
    (s one : V) (v : ℂ) (u : WeylPair) where
  z : WeylPair
  hz : spinRay (conj z) 0 = 1
  b : V
  expansion : MovingSite F x u z s (F.rayCurrent u)
    (F.oneForm (spaceVector x) (conj u)) b
  line : LineFrame C x u (s-v • one) (F.rayCurrent u)
    (F.oneForm (spaceVector x) (conj u)) b
  R : RotationFields V
  A' : RotationTests T
  φ : T →ₗ[ℂ] V →ₗ[ℂ] W
  g : DottedFrame S (conj u) R.q
  L : PointBoost R.q
  shell : RotationShell R A' φ ι'
  a₀ : CollisionDescent K fp g u L shell
  G : AngularMotion D K.N (conj u) (R.along u) R.q
  ref : InwardFrame C x u s (F.rayCurrent u)
    (F.oneForm (spaceVector x) (conj u)) b (a₀.pointSum G)
  hp : ∀ i, R.p i = F.rightHook.p i (conj u)
  hq : R.q = F.rightHook.q z
  high : g.pointFields K.v C.full Z
  U : WilsonWord E
  M : WilsonWord E
  match_ray : ∀ᶠ t in atTop, (∑ k, U.c k t • U.O k) =
    K.i ((∑ i, u i • (a₀.U i).localSum () t) + G.U.localSum (D.ev K.w) t)
  hu : ∀ c, 0 < c → ∀ᶠ t in atTop, cut c (U.field t) =
    C.lineW x s (F.rayCurrent u) (Real.exp (-t)) c
  hn : ∀ c, 0 < c → ∀ t, 0 ≤ t → cut c ((K.ray (conj u)).field t) =
    C.logN x s (F.oneForm (spaceVector x) (conj u)) c (-t)
  hm : ∀ c, 0 < c → ∀ t, 0 ≤ t → cut c (M.field t) =
    C.logM x s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b c (-t)

variable {C} {δ : ℝ} [IsTopologicalGroup Λ] [LocallyCompactSpace Λ]
    [SecondCountableTopology Λ]

theorem UnitGradient.collision_circle (hc : ∀ p, Continuous fun r => Z.action.momentum r p)
    (k : ScalarIdentity F one) (hnorm : C.normalizedUnit one)
    (hs : SingleParity F false s) (hx : x ≠ 0) (hw : spaceVector x = (1/2:ℝ) • w)
    (growth : PolynomialCut cut)
    (point : ∀ c, 0 < c → ∀ v, cut c (K.i v) = C.full v c)
    (cap : CapLift Z.action)
    (rays : ∀ u, spinRay u 0 = 1 → ⟪w,spinRay u⟫_ℝ = 0 →
      Nonempty (CollisionRay T W ι' C K fp cut x s one v u)) :
    Z.shell.RootedGradient δ C.primary v w := by
  have hf : SingleParity F false (s-v • one) := by
    intro t
    rw [map_sub,map_smul,k.even t,hs t,smul_zero,sub_zero]
  refine ⟨C.outside hx hf (K.onBands fp cut),fun u hu he χ hχ => ?_⟩
  obtain ⟨r⟩ := rays u hu he
  obtain ⟨_,p⟩ := χ.patch _ hχ
  exact r.a₀.transfer r.G hc k hnorm r.expansion r.line r.ref hx hw r.hz r.U r.M
    growth point r.hp r.hq r.high r.match_ray r.hu r.hn r.hm cap p

#print axioms XuGap.UnitGradient.collision_circle

end XuGap
