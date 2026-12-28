import XuGap.CollisionPoint

/-!
# Unit separation in the same point multiplet as the physical pairs

The common gradient is cut after the first displacement integral.
The fixed even term uses the complementary charge of the moving site.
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

theorem HookFrame.along_read {R : RotationFields V} (B : HookFrame V)
    (hp : ∀ i, R.p i = B.p i (conj u)) (v : V) :
    R.along u v = B.direction v u (conj u) := by
  simp only [RotationFields.along,Fin.sum_univ_two,hp,HookFrame.p,HookFrame.direction,
    spinEval,spinColumn,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply]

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

include h in
theorem MovingSite.unit_read (hx : x ≠ 0) (hc : 0 < c)
    (cut : E →L[ℂ] (H →L[ℂ] H)) (U M : WilsonWord E)
    (point : ∀ v, cut (K.i v) = C.full v c)
    (hp : ∀ i, R.p i = F.rightHook.p i (conj u))
    (hq : R.q = F.rightHook.q z)
    (even : SingleParity F false (a₀.pointSum G))
    (match_ray : ∀ᶠ t in atTop, (∑ k, U.c k t • U.O k) =
      K.i ((∑ i, u i • (a₀.U i).localSum () t) + G.U.localSum (D.ev K.w) t))
    (hw : ∀ᶠ t in atTop, cut (U.field t) = C.lineW x s a (Real.exp (-t)) c)
    (hn : ∀ t, 0 ≤ t → cut ((K.ray (conj u)).field t) = C.logN x s d c (-t))
    (hm : ∀ t, 0 ≤ t → cut (M.field t) = C.logM x s a d b c (-t)) :
    C.lineW x s a 1 c =
      J.rayAct u c (cut (K.gradient fp (conj u))) +
      bandAct (Z.spinBandBar c (conj z)) false (cut (a₀.unitEven G M)) +
      J.rayAct u c (C.full (g.higher K.v) c) := by
  rw [h.wilson C hx hc fp cut U _ M hw hn hm,a₀.local_terms G U match_ray,
    point,K.apply,CollisionDescent.unitEven]
  simp only [map_add,Pi.add_apply,point,F.rightHook.along_read hp,hq,
    C.derivative_read hc,C.polar_bar even z hc.le]
  abel

#print axioms XuGap.HookFrame.along_read
#print axioms XuGap.MovingSite.unit_read

end XuGap
