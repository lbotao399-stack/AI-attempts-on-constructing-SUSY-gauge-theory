import MovingProjector

/-! Closed witnesses for spectral projection and for the presence of
a singular height in a half-open interval, including its lower tail. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

open scoped Matrix.L2OpNorm
open Set

theorem exists_closed {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SigmaCompactSpace X] [TopologicalSpace Y] [SigmaCompactSpace Y]
    (S : Set (X × Y)) (hs : IsClosed S) :
    MeasurableSet {x | ∃ y, (x,y) ∈ S} := by
  have he : {x | ∃ y, (x,y) ∈ S} = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨(x,y),hy,rfl⟩
    · rintro ⟨⟨x,y⟩,hy,rfl⟩
      exact ⟨y,hy⟩
  have hk := isSigmaCompact_univ.of_isClosed_subset hs (Set.subset_univ _)
  obtain ⟨K,hK,h⟩ := hk.image continuous_fst
  rw [he,← h]
  exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet

omit [NeZero n] in
theorem projection_test (C : Set (Op n)) (hC : IsClosed C) :
    MeasurableSet {H : Op n | ∃ y : Op n × Op n, Resolvent H y.1 y.2 ∧ y.1 ∈ C} := by
  let S := {t : Op n × Op n × Op n | Resolvent t.1 t.2.1 t.2.2 ∧ t.2.1 ∈ C}
  have hs : IsClosed S := by
    unfold S Resolvent
    simp only [setOf_and]
    refine ((isClosed_eq ?_ continuous_const).inter
      ((isClosed_eq ?_ continuous_const).inter ((isClosed_eq ?_ ?_).inter
        (isClosed_eq ?_ ?_)))).inter (hC.preimage (continuous_fst.comp continuous_snd))
    all_goals fun_prop
  haveI : SigmaCompactSpace (Op n × Op n) := by
    haveI : ProperSpace (Op n) := FiniteDimensional.proper ℝ _
    constructor
    rw [← Metric.iUnion_closedBall_nat (0 : Op n × Op n)]
    exact isSigmaCompact_iUnion_of_isCompact _ (fun _ => isCompact_closedBall _ _)
  exact exists_closed S hs

variable {Ω : Type*} [MeasurableSpace Ω] (g : Ω → Config n)

theorem measurable_shift (hd : Measurable (fun ω => overlap (g ω)))
    (c : Ω → ℝ) (hc : Measurable c) :
    Measurable (fun ω => shifted (g ω) (c ω)) := by
  have h : Continuous (fun p : Op n × ℝ =>
      star p.1 * p.1 - ((p.2^2:ℝ):ℂ) • (1:Op n)) := by fun_prop
  unfold shifted inverseEnergy
  have e := h.measurable.comp (hd.prodMk hc)
  simpa only [Function.comp_def] using e

theorem measurable_projection (hd : Measurable (fun ω => overlap (g ω)))
    (c : Ω → ℝ) (hc : Measurable c) :
    Measurable (fun ω => heightProjection (g ω) (c ω)) := by
  apply measurable_of_isClosed
  intro C hC
  let F := fun ω => shifted (g ω) (c ω)
  have he : (fun ω => heightProjection (g ω) (c ω)) ⁻¹' C =
      F ⁻¹' {H | ∃ y : Op n × Op n, Resolvent H y.1 y.2 ∧ y.1 ∈ C} := by
    ext ω
    obtain ⟨R,hR⟩ := projector_exists (g ω) (c ω)
    constructor
    · exact fun h => ⟨(_,R),hR,h⟩
    · rintro ⟨⟨P,V⟩,hp,hc⟩
      change heightProjection (g ω) (c ω) ∈ C
      rw [projector_unique hR hp]
      exact hc
  rw [he]
  exact measurable_shift g hd c hc (projection_test C hC)

omit [NeZero n] in
theorem root_presence (a : ℝ) :
    MeasurableSet {p : Op n × ℝ | ∃ c : ℝ, a ≤ c ∧ c < p.2 ∧
      (star p.1 * p.1 - ((c^2 : ℝ) : ℂ) • (1 : Op n)).det = 0} := by
  let S := {t : (Op n × ℝ) × ℝ × ℝ |
    a ≤ t.2.1 ∧ t.2.1 ≤ t.1.2 ∧ (t.1.2-t.2.1)*t.2.2 = 1 ∧
    (star t.1.1 * t.1.1 - ((t.2.1^2:ℝ):ℂ) • (1:Op n)).det = 0}
  have hs : IsClosed S := by
    unfold S
    simp only [setOf_and]
    refine (isClosed_le continuous_const ?_).inter ((isClosed_le ?_ ?_).inter
      ((isClosed_eq ?_ continuous_const).inter
        (isClosed_eq (Continuous.matrix_det ?_) continuous_const)))
    all_goals fun_prop
  convert exists_closed S hs using 1
  ext p
  constructor
  · rintro ⟨c,hc,hb,hd⟩
    exact ⟨(c,(p.2-c)⁻¹),hc,hb.le,mul_inv_cancel₀ (sub_ne_zero.mpr hb.ne'),hd⟩
  · rintro ⟨⟨c,v⟩,hc,hb,hw,hd⟩
    refine ⟨c,hc,lt_of_le_of_ne hb ?_,hd⟩
    intro eq
    change (p.2-c)*v = 1 at hw
    rw [show c = p.2 from eq,sub_self,zero_mul] at hw
    exact zero_ne_one hw

#print axioms XuGap.MovingObserver.exists_closed
#print axioms XuGap.MovingObserver.projection_test
#print axioms XuGap.MovingObserver.measurable_shift
#print axioms XuGap.MovingObserver.measurable_projection
#print axioms XuGap.MovingObserver.root_presence

end XuGap.MovingObserver
