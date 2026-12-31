import ChargeLimit.FreeSmear
import ChargeLimit.FreeSeparated

/-! A common open interval of inverse separations valid on the
*entire* support of the four profiles. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Free
open Tubes

abbrev Param := ℝ × Double

def safe : Set Param :=
  {z | z.1 • (z.2.1.1 - z.2.2.2) + tick 1 ≠ 0} ∩
  {z | z.1 • (z.2.2.1 - z.2.1.2) + (-tick 1) ≠ 0}

theorem safe_open : IsOpen safe :=
  (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)

def support4 (g : Test) := region g ×ˢ region g

variable {g : Test}

lemma Probe.compact4 (h : Probe g) : IsCompact (support4 g) :=
  h.region_compact.prod h.region_compact

theorem Probe.window (h : Probe g) :
    ∃ u : Set ℝ, IsOpen u ∧ 0 ∈ u ∧ u ×ˢ support4 g ⊆ safe := by
  have hn : tick 1 ≠ 0 := by
    intro he
    have ht := tick_time 1
    rw [he] at ht
    exact zero_ne_one ht
  have hs : ({0} : Set ℝ) ×ˢ support4 g ⊆ safe := by
    rintro ⟨s,p⟩ ⟨hs,_⟩
    have h0 : s = 0 := hs
    simp [safe,h0,hn]
  obtain ⟨u,v,hu,_,h0,hv,hs⟩ := generalized_tube_lemma isCompact_singleton h.compact4 safe_open hs
  exact ⟨u,hu,h0 rfl,(Set.prod_mono_right hv).trans hs⟩

lemma crossing_continuous (a b : Color) {z : Param} {x : Param → X} (hx : Continuous x)
    (y : X) (hn : z.1 • x z + y ≠ 0) :
    ContinuousAt (fun q : Param => crossing a b q.1 (x q) y) z := by
  have hh : Continuous (fun q : Param => (q.1:ℂ)^3) := by fun_prop
  exact hh.continuousAt.smul ((line_continuous a b hn).comp
    (f:=fun q : Param => q.1 • x q + y) (by fun_prop))

lemma corner_continuous (a b : Color) {z : Param} {x : Param → Pair} (hx : Continuous x)
    (h : Probe g) (hn : x z ∈ region g) :
    ContinuousAt (fun q => line a b ((x q).1 - (x q).2)) z :=
  (line_continuous a b (h.distance hn)).comp (f:=fun q => (x q).1 - (x q).2) (by fun_prop)

set_option maxHeartbeats 600000 in
lemma resolved_continuous (h : Probe g) {z : Param} (hz : z ∈ safe) (hm : z.2 ∈ support4 g) :
    ContinuousAt (Function.uncurry resolved) z := by
  unfold ContinuousAt Function.uncurry resolved four
  iterate 4
    apply tendsto_finsetSum
    intro _ _
  rename_i a _ b _ c _ d _
  exact (det_continuous
    (corner_continuous a b (x:=fun q => q.2.1) (by fun_prop) h hm.1)
    (crossing_continuous a d (x:=fun q => q.2.1.1 - q.2.2.2) (by fun_prop) (tick 1) hz.1)
    (crossing_continuous c b (x:=fun q => q.2.2.1 - q.2.1.2) (by fun_prop) (-tick 1) hz.2)
    (corner_continuous c d (x:=fun q => q.2.2) (by fun_prop) h hm.2)).tendsto

end ChargeLimit.Free
