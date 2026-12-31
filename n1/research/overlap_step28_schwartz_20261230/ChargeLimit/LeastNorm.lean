import ChargeLimit.Pick
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! There is a Borel selector of minimum norm on the nonempty
fibers. No boundedness or uniqueness of the solution sets is needed. -/
noncomputable section
open Metric Set TopologicalSpace
namespace ChargeLimit.Selection
variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [ProperSpace Y]
  {F : Set (X × Y)}

def fiber (F : Set (X × Y)) (x : X) : Set Y := {y | (x,y) ∈ F}
def minimum (F : Set (X × Y)) (x : X) := infDist (0:Y) (fiber F x)

omit [ProperSpace Y] in
lemma closed_fiber (hc : IsClosed F) (x : X) : IsClosed (fiber F x) :=
  hc.preimage (continuous_const.prodMk continuous_id)

lemma attains (hc : IsClosed F) {x : X} (hx : (fiber F x).Nonempty) :
    ∃ y, (x,y) ∈ F ∧ ‖y‖ = minimum F x := by
  obtain ⟨y,hy,he⟩ := (closed_fiber hc x).exists_infDist_eq_dist hx 0
  exact ⟨y,hy,by rw [minimum,he,dist_zero_left]⟩

omit [ProperSpace Y] [TopologicalSpace X] in
lemma min_le {x : X} {y : Y} (hy : (x,y) ∈ F) : minimum F x ≤ ‖y‖ := by
  simpa only [minimum,dist_zero_left] using infDist_le_dist_of_mem (x:=(0:Y)) (s:=fiber F x) (y:=y) hy

def limited (F : Set (X × Y)) : Set ((X × ℝ) × Y) :=
  {a | (a.1.1,a.2) ∈ F ∧ ‖a.2‖ ≤ a.1.2}

omit [ProperSpace Y] in
lemma closed_limited (hc : IsClosed F) : IsClosed (limited F) :=
  (hc.preimage ((continuous_fst.fst).prodMk continuous_snd)).inter
    (isClosed_le continuous_snd.norm continuous_fst.snd)

variable [MeasurableSpace X] [OpensMeasurableSpace X]

theorem measurable_feasible (hc : IsClosed F) :
    MeasurableSet {x | (fiber F x).Nonempty} := by
  have he : {x | (fiber F x).Nonempty} = ⋃ n : ℕ, {x | hit F x n 0} := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (dist y 0)
      exact ⟨n,y,hy,hn.le⟩
    · rintro ⟨_,y,hy,_⟩
      exact ⟨y,hy⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => (closed_hit hc _ _).measurableSet

theorem measurable_minimum (hc : IsClosed F) : Measurable (minimum F) := by
  apply measurable_of_Iic
  intro r
  have he : minimum F ⁻¹' Iic r = {x | hit F x r 0} ∪
      ({x | (fiber F x).Nonempty}ᶜ ∩ {_x : X | 0 ≤ r}) := by
    ext x
    simp only [mem_preimage,mem_Iic,mem_union,mem_inter_iff,mem_compl_iff,mem_setOf_eq]
    constructor
    · intro h
      by_cases hx : (fiber F x).Nonempty
      · obtain ⟨y,hy,h₁⟩ := attains hc hx
        exact Or.inl ⟨y,hy,by rwa [dist_zero_right,h₁]⟩
      · exact Or.inr ⟨hx,by simpa [minimum,not_nonempty_iff_eq_empty.mp hx] using h⟩
    · rintro (⟨y,hy,hr⟩|⟨hx,hr⟩)
      · rw [dist_zero_right] at hr
        exact (min_le hy).trans hr
      · simpa [minimum,not_nonempty_iff_eq_empty.mp hx] using hr
  rw [he]
  apply (closed_hit hc _ _).measurableSet.union
  apply (measurable_feasible hc).compl.inter
  by_cases hr : 0 ≤ r <;> simp [hr]

variable [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def least (F : Set (X × Y)) (x : X) : Y := pick (limited F) (x,minimum F x)

theorem measurable_least (hc : IsClosed F) : Measurable (least F) :=
  (measurable_pick (closed_limited hc)).comp (measurable_id.prodMk (measurable_minimum hc))

omit [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem least_spec (hc : IsClosed F) {x : X} (hx : ∃ y, (x,y) ∈ F) :
    (x,least F x) ∈ F ∧ ∀ y, (x,y) ∈ F → ‖least F x‖ ≤ ‖y‖ := by
  obtain ⟨y,hy,he⟩ := attains hc (x:=x) hx
  have ha : ((x,minimum F x),least F x) ∈ limited F :=
    pick_mem (closed_limited hc) ⟨y,hy,he.le⟩
  exact ⟨ha.1,fun _ hz => ha.2.trans (min_le hz)⟩

end ChargeLimit.Selection
