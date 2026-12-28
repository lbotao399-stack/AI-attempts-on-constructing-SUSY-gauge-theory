import XuGap.InwardLocal
import XuGap.PhysicalKey

/-!
# Both inner variations of the unit primitive are localized

First keep t finite. Only the radius of localization is fixed as
the two sites collide. The Wilson norm supplies the common control
when passing to the integrated finite part.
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
variable {C} {p : Bool} {v w : V} {r R : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]
variable {cut : ℝ → E →L[ℂ] (H →L[ℂ] H)}
    (hs : C.HasParity false s) (ha : C.HasParity true a)
    (hd : C.HasParity true d) (hb : C.HasParity false b)

include hs ha hd hb in
theorem MultipletChart.inward_support (hu : spinRay u 0 = 1) (hx : x ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    InnerSupport Z physicalUnit (1+‖x‖+columnBump.rOut) u
      (fun c => C.logM x s a d b c (-t)) := by
  have h := Real.exp_pos (-t)
  have k := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have e := (hb.short_pair hs hu hx h k).sub (hs.short_pair hb hu hx h k)
  have o := (hd.short_pair ha hu hx h k).add (ha.short_pair hd hu hx h k)
  exact (e.add o).smul (Real.exp (-t) : ℂ)

include hs ha hd hb in
theorem MultipletChart.unit_support (hu : spinRay u 0 = 1) (hx : x ≠ 0)
    (M : WilsonWord E) (fp : FinitePart) (point : V) (hp : C.HasParity false point)
    (hc : PolynomialCut cut)
    (hm : ∀ c, 0 < c → ∀ t, 0 ≤ t → cut c (M.field t) = C.logM x s a d b c (-t)) :
    InnerSupport Z physicalUnit (1+‖x‖+columnBump.rOut) u
      (fun c => C.full point c + cut c (M.integrated fp)) := by
  have h : 1+columnBump.rOut ≤ 1+‖x‖+columnBump.rOut := by linarith [norm_nonneg x]
  refine (hp.short hu h).add (M.inner_support fp hc hu ?_)
  intro t ht
  exact (MultipletChart.inward_support hs ha hd hb hu hx ht).congr
    (fun c h' => (hm c h' t ht).symm)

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

include hs ha hd hb in
theorem CollisionDescent.support (hu : spinRay u 0 = 1) (hx : x ≠ 0)
    (M : WilsonWord E) (hp : C.HasParity false (a₀.pointSum G))
    (hc : PolynomialCut cut)
    (hi : ∀ c, 0 < c → ∀ v, cut c (K.i v) = C.full v c)
    (hm : ∀ c, 0 < c → ∀ t, 0 ≤ t → cut c (M.field t) = C.logM x s a d b c (-t)) :
    InnerSupport Z physicalUnit (1+‖x‖+columnBump.rOut) u
      (fun c => cut c (a₀.unitEven G M)) := by
  apply (MultipletChart.unit_support hs ha hd hb hu hx M fp _ hp hc hm).congr
  intro c h'
  rw [unitEven,map_add,hi c h']

#print axioms XuGap.MultipletChart.inward_support
#print axioms XuGap.MultipletChart.unit_support
#print axioms XuGap.CollisionDescent.support

end XuGap
