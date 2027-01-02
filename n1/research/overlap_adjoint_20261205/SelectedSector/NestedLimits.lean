import SelectedSector.OrderedLimits
import Mathlib.Order.Filter.Curry

/-! Prepending a reconstruction limit retains the order of the
regulator limits. A bound can be tested successively, with all
inner choices allowed to depend on earlier ones. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
variable {J : Type*} {g : Filter J} {a : J → D → K → ℂ} {z : J → ℂ} {x : ℂ}

theorem OrderedLimit.prepend (h : ∀ j, OrderedLimit p c (a j) (z j))
    (k : Tendsto z g (𝓝 x)) :
    OrderedLimit (g.curry p) (fun u => c u.2) (fun u => a u.1 u.2) x := by
  unfold OrderedLimit at h
  choose b hb tb using h
  refine ⟨fun u => b u.1 u.2,eventually_curry_iff.mpr (Eventually.of_forall hb),?_⟩
  refine tendsto_def.mpr fun s hs => ?_
  obtain ⟨v,hv,hopen,hx⟩ := mem_nhds_iff.mp hs
  rw [mem_curry_iff]
  filter_upwards [k.eventually (hopen.mem_nhds hx)] with j hj
  exact ((tb j).eventually (hopen.mem_nhds hj)).mono fun _ h' => hv h'

#print axioms XuGap.SelectedSector.OrderedLimit.prepend
end XuGap.SelectedSector
