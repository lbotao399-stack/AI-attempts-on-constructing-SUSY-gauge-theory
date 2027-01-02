import SelectedSector.EmptyWard
import SelectedSector.PureProduct

/-! The same ordered scalar test determines its empty coefficient
from one physical normalization, and is closed under both dotted
charges after every linear finite part. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R}
attribute [local instance] sphere_compact
variable {I : Type} {p : Separated I V} {L : SiteData I V}

variable {s u : V} {ρ : SphereLaw} {i : I} {k : ι}
variable (tests : SeparatedTests P p L)
    (a : ScalarSource C s u) (Φ : TestExpansion p (ρ.meanTest L.angular s)) (c : FinitePart)

include tests a in
theorem angular_closed (j : Fin 2) :
    F.bar j (Φ.word.part c ()) = 0 := by
  apply p.detects
  intro m
  rw [(tests.dotted j).one,←Φ.word.test_part,map_zero]
  apply c.limit
  apply tendsto_const_nhds.congr'
  filter_upwards [(tests.dotted j).small m] with t ht
  change (0:ℂ) = ρ.pair 1 (L.angular ((tests.dotted j).move m) t) s s
  simp only [SphereLaw.pair_apply,ht,a.closed,map_zero,LinearMap.zero_apply,add_zero]

include tests a in
theorem empty_angular
    (he : EmptyWard P L i)
    (hs : VacuumSite Z k (L.radius i) (fun y => L.obs i y s s))
    (h : Chiral Z.fields k) :
    p.eval i (Φ.word.part c ()) = point Z.fields k ^ 2 := by
  rw [←Φ.word.test_part]
  apply c.limit
  obtain ⟨x,hx,hr,e⟩ := hs.read h
  letI := ρ.prob
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_radial (L.pos i)] with t ht
  change _ = ρ.meanTest L.angular s () i t
  rw [SphereLaw.scalar_mean]
  have b (ω : UnitSphere₃) : L.angular i t s s ω = point Z.fields k ^ 2 := by
    rw [L.angular_apply i ht]
    have hv : ‖(Real.exp (-t)/2) • ω.val‖ = Real.exp (-t)/2 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),ω.property,mul_one]
    have hz := norm_pos_iff.mp ((show 0 < Real.exp (-t)/2 by positivity).trans_eq hv.symm)
    rw [relativeSite_apply,smul_neg]
    exact (he.constant a tests.position hz (hv.trans_lt ht) hx hr).trans e
  simp_rw [b]
  simp

#print axioms XuGap.SelectedSector.angular_closed
#print axioms XuGap.SelectedSector.empty_angular
end XuGap.SelectedSector
