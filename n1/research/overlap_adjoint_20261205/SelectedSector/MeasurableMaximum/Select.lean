import MaximumWord.Actual

/-! A closed constraint on a compact metric space of rows. Hitting any closed ball is a Borel condition on the input parameters. -/
namespace XuGap.MeasurableMaximum
noncomputable section
open scoped BigOperators

section
open MeasureTheory TopologicalSpace Filter Topology Metric
variable {Ω X Y : Type} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [Nonempty Y]
    (p : Ω → X) (hp : Measurable p)
    (C : Set (X × Y)) (hc : IsClosed C) (full : ∀ w, ∃ y, (p w,y) ∈ C)

def hit (w : Ω) (r : ℝ) (v : Y) := ∃ z, (p w,z) ∈ C ∧ dist v z ≤ r

omit [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] in
include hp hc in
theorem borel (r : ℝ) (v : Y) : MeasurableSet {w | hit p C w r v} := by
  let E := C ∩ {x : X × Y | dist v x.2 ≤ r}
  have h : IsClosed E :=
    hc.inter (isClosed_le (continuous_const.dist continuous_snd) continuous_const)
  have m := (isClosedMap_fst_of_compactSpace _ h).measurableSet.preimage hp
  have a : {w | hit p C w r v} = p ⁻¹' (Prod.fst '' E) := by
    ext w
    constructor
    · rintro ⟨z,t⟩
      exact ⟨(p w,z),t,rfl⟩
    rintro ⟨⟨x,z⟩,t,hx⟩
    change x = p w at hx
    subst x
    exact ⟨z,t⟩
  exact a ▸ m

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y] in
theorem choose_index [SeparableSpace Y] (P : Ω → Y → Prop)
    (h : ∀ v, MeasurableSet {w | P w v})
    (e : ∀ w, ∃ i, P w (denseSeq Y i)) :
    ∃ v : Ω → Y, Measurable v ∧ ∀ w, P w (v w) := by
  classical
  exact ⟨fun w => denseSeq Y (Nat.find (e w)),
    (measurable_of_countable _).comp (measurable_find e (fun _ => h _)),fun w => Nat.find_spec (e w)⟩

end

/-! At every depth choose a measurable centre close to the exact fibre. At the next depth restrict the distance to the preceding centre. -/
section
open MeasureTheory TopologicalSpace Filter Topology Metric
variable {Ω X Y : Type} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [Nonempty Y]
    (p : Ω → X) (hp : Measurable p)
    (C : Set (X × Y)) (hc : IsClosed C) (full : ∀ w, ∃ y, (p w,y) ∈ C)
local notation "r" => (1/2 : ℝ)

def Stage (n : ℕ) := {v : Ω → Y // Measurable v ∧ ∀ w, hit p C w (r^n) (v w)}

include hp hc

omit [BorelSpace Y] in
include full in
theorem initial : Nonempty (Stage p C 0) := by
  obtain ⟨v,h,t⟩ := choose_index (fun w y => hit p C w (r^0) y)
    (borel p hp C hc _) (fun w => by
      obtain ⟨z,hz⟩ := full w
      obtain ⟨i,a⟩ := (denseRange_denseSeq Y).exists_dist_lt z (ε:=r^0) (by positivity)
      exact ⟨i,z,hz,by rw [dist_comm]; exact a.le⟩)
  exact ⟨⟨v,h,t⟩⟩

theorem step (n : ℕ) (v : Stage p C n) :
    ∃ u : Stage p C (n+1), ∀ w, dist (v.val w) (u.val w) ≤ 2*r^n := by
  obtain ⟨u,b,e⟩ := choose_index
    (fun w y => hit p C w (r^(n+1)) y ∧ dist (v.val w) y ≤ 2*r^n)
    (fun y => (borel p hp C hc _ y).inter
      (measurableSet_le (v.property.1.dist measurable_const) measurable_const)) (fun w => by
        obtain ⟨z,hz,d⟩ := v.property.2 w
        obtain ⟨i,a⟩ := (denseRange_denseSeq Y).exists_dist_lt z (ε:=r^(n+1)) (by positivity)
        refine ⟨i,⟨z,hz,by rw [dist_comm]; exact a.le⟩,(dist_triangle _ z _).trans ?_⟩
        exact (add_le_add d a.le).trans (by rw [pow_succ]; linarith [show 0 ≤ r^n by positivity]))
  exact ⟨⟨u,b,fun w => (e w).1⟩,fun w => (e w).2⟩

end

/-! The consecutive distances have a geometric majorant. Their limit is measurable and belongs to the closed constraint at every input. -/
section
open MeasureTheory TopologicalSpace Filter Topology Metric
variable {Ω X Y : Type} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [Nonempty Y]
    (p : Ω → X) (hp : Measurable p)
    (C : Set (X × Y)) (hc : IsClosed C) (full : ∀ w, ∃ y, (p w,y) ∈ C)
local notation "r" => (1/2 : ℝ)

include hp hc full

theorem select : ∃ v : Ω → Y, Measurable v ∧ ∀ w, (p w,v w) ∈ C := by
  let v : ∀ n, Stage p C n := Nat.rec (motive:=Stage p C)
    (Classical.choice (initial p hp C hc full))
    (fun n z => (step p hp C hc n z).choose)
  let u (n : ℕ) := (v n).val
  have h (w : Ω) : CauchySeq (fun n => u n w) := by
    refine cauchySeq_of_le_geometric r 2 (by norm_num) (fun n => ?_)
    exact (step p hp C hc n (v n)).choose_spec w
  choose f a using fun w => cauchySeq_tendsto_of_complete (h w)
  refine ⟨f,measurable_of_tendsto_metrizable (f:=u)
    (fun n => (v n).property.1) (tendsto_pi_nhds.mpr a),?_⟩
  intro w
  choose z b d using fun n => (v n).property.2 w
  have t : Tendsto z atTop (𝓝 (f w)) :=
    (a w).congr_dist (squeeze_zero (fun _ => dist_nonneg) d
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  exact hc.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds t) (Eventually.of_forall b)

end

end
end XuGap.MeasurableMaximum
#print axioms XuGap.MeasurableMaximum.hit
#print axioms XuGap.MeasurableMaximum.borel
#print axioms XuGap.MeasurableMaximum.choose_index
#print axioms XuGap.MeasurableMaximum.Stage
#print axioms XuGap.MeasurableMaximum.initial
#print axioms XuGap.MeasurableMaximum.step
#print axioms XuGap.MeasurableMaximum.select
