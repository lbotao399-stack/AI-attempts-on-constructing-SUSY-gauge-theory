import XuGap.InwardFrame

/-!
# Shell bound for the output of the collision

The point term and both variations of the integrated term have
the same reference radius. The estimate includes the strict
timelike limit on the vacuum.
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

theorem CollisionDescent.unit_shell (hx : x ≠ 0)
    (M : WilsonWord E) (N : InwardFrame C x u s a d b (a₀.pointSum G))
    (hc : PolynomialCut cut)
    (hi : ∀ c, 0 < c → ∀ w, cut c (K.i w) = C.full w c)
    (hm : ∀ c, 0 < c → ∀ t, 0 ≤ t → cut c (M.field t) = C.logM x s a d b c (-t))
    (cap : CapLift Z.action) (p : TransferPatch χ (spinRay u) r) :
    ShellEstimate J.interior (Z.fields.vacuum : H) δ 3 (1/2)
      (Z.shell.read χ.test (fun c => cut c (a₀.unitEven G M))) := by
  have d := a₀.support N.scalar N.current N.velocity N.primitive G N.frame.lab hx M
    N.point hc hi hm
  have e := MultipletChart.unit_support N.scalar' N.current' N.velocity' N.primitive'
    N.frame.axes (N.positions.nonzero hx) M fp N.Q N.point' (hc.axes N.frame.axesBoost)
    (fun _ h _ ht => N.axes M hm hx h ht)
  refine N.frame.fixed_shell cap d e (fun E => ?_) p
  exact SliceTurn.congr (D' := fun c => cut c (a₀.unitEven G M))
    (N.integrated M fp hm hx E) (fun c h => by simp only [CollisionDescent.unitEven,map_add,hi c h])
    (fun _ _ => rfl)

#print axioms XuGap.CollisionDescent.unit_shell

end XuGap
