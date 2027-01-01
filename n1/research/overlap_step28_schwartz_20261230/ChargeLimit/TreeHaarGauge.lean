import ChargeLimit.TreeHaarDensity

/-! Transport the free coordinates under arbitrary coarse gauge transformations. This proves gauge invariance at every coarse field. -/
noncomputable section
open Paper MeasureTheory Set
open scoped Topology Classical
namespace ChargeLimit.TreeHaar
open Whitney (Bit root node lo hi)
open Forest (Anchored Fixed Branch lift reduce top)
open Haar (Edge Links law)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {b : Bit}
variable {U W : GaugeField (N*2)} {V : GaugeField N}

variable {F : Links (Free N)}

variable {G : Links (Child N)}

variable {c : SU2 → ℝ} {β : ℝ}

variable (t : Paper.Lattice N → SU2)

def cell (y : Paper.Lattice (N*2)) : SU2 := t ((Whitney.cells N).symm y).1

lemma cell_node (x : Lattice N) (b : Bit) : cell t (node x b) = t x := by
  rw [cell,← Whitney.cells_apply,Equiv.symm_apply_apply]

lemma cell_root (x : Lattice N) : cell t (fineSite x) = t x := by
  rw [← Whitney.at_root,cell_node]

lemma cell_fixed (h : Fixed U) : Fixed (gaugeTransform (cell t) U) := by
  intro x b i hi
  simp only [gaugeTransform,Whitney.step_lo x hi.low,cell_node,h x b i hi,mul_one,mul_inv_cancel]

theorem cell_links (U : GaugeField (N*2)) :
    fermionLinks (gaugeTransform (cell t) U) = gaugeTransform t (fermionLinks U) := by
  change Forest.coarse (Forest.gauge (cell t) U) = Forest.gauge t (Forest.coarse U)
  funext ⟨x,i⟩
  simp only [Forest.coarse,Forest.pair_gauge,← site_twice,cell_root,Forest.gauge]

def act (F : Links (Free N)) : Links (Free N) :=
  fun e => cell t e.val.1 * F e * (cell t (e.val.1 + unitStep e.val.2))⁻¹

theorem act_law : MeasurePreserving (act t) (law (Free N)) (law (Free N)) := by
  let L : Links (Free N) := fun e => cell t e.val.1
  let R : Links (Free N) := fun e => (cell t (e.val.1 + unitStep e.val.2))⁻¹
  exact (Haar.right R).comp (Haar.left L)

theorem commute (V : GaugeField N) (F : Links (Free N)) :
    fill (gaugeTransform t V) (act t F) = gaugeTransform (cell t) (fill V F) := by
  refine determine (fixed _ _) (cell_fixed t (fixed _ _)) ?_ ?_
  · rw [product,cell_links,product]
  intro e
  rw [free,gaugeTransform,free]
  rfl

theorem invariant (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    density β c (gaugeTransform t V) = density β c V := by
  have he (F : Links (Free N)) :
      wilsonWeight β c (fill (gaugeTransform t V) (act t F)) = wilsonWeight β c (fill V F) := by
    rw [commute]
    exact (wilsonFamily N β hc).invariant _ _
  rw [density,← (act_law t).map_eq,integral_map (act_law t).measurable.aemeasurable
    (cont β hc _).aestronglyMeasurable]
  simp only [he,density]

end ChargeLimit.TreeHaar
