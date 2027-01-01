import ChargeLimit.TreeHaarMark
import ChargeLimit.HaarSupport

/-! The actual nonnegative gauge marginal and its support on coarse fields. -/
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

def density (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  ∫ F, wilsonWeight β c (fill V F) ∂law (Free N)

lemma cont (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    Continuous fun F => wilsonWeight β c (fill V F) :=
  (wilsonFamily N β hc).continuous.comp (section_cont V)

lemma integrable (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    Integrable (fun F => wilsonWeight β c (fill V F)) (law (Free N)) :=
  (cont β hc V).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous (β : ℝ) (hc : IsCutoff c) : Continuous (density (N:=N) β c) := by
  have he : Continuous (Function.uncurry (fun V : GaugeField N =>
      fun F => wilsonWeight β c (fill V F))) :=
    (wilsonFamily N β hc).continuous.comp (fill_cont N)
  simpa only [MeasureTheory.setIntegral_univ] using!
    continuous_parametric_integral_of_continuous (μ:=law (Free N)) he isCompact_univ

lemma nonneg (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) : 0 ≤ density β c V :=
  integral_nonneg fun _ => (wilsonFamily N β hc).nonneg _

theorem upper (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    density β c V ≤ Optimum.maximum β hc V := by
  have h := (Optimum.maximize β hc V).choose_spec
  have b (F : Links (Free N)) : wilsonWeight β c (fill V F) ≤ Optimum.maximum β hc V :=
    h.2 _ (product V F)
  simpa [density] using integral_mono (integrable β hc V) (integrable_const _) b

theorem positive (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    0 < density β c V ↔ 0 < Optimum.maximum β hc V := by
  refine ⟨fun h => h.trans_le (upper β hc V),fun h => ?_⟩
  let U := (Optimum.maximize β hc V).choose
  have he : fermionLinks U = V := (Optimum.maximize β hc V).choose_spec.1
  have hp : 0 < wilsonWeight β c (fill V (read U)) := by
    rw [← he,fill_read,Optimum.reduced_weight hc]
    exact h
  have hn (F : Links (Free N)) : 0 ≤ wilsonWeight β c (fill V F) :=
    (wilsonFamily N β hc).nonneg _
  rw [density,integral_pos_iff_support_of_nonneg hn (integrable β hc V)]
  exact Measure.measure_pos_of_mem_nhds (x:=read U) _
    (((cont β hc V).continuousAt.eventually (lt_mem_nhds hp)).mono fun _ => ne_of_gt)

theorem exists_positive (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    0 < density β c V ↔ ∃ U : GaugeField (N*2), fermionLinks U = V ∧
      0 < wilsonWeight β c U := by
  rw [positive β hc]
  have h := (Optimum.maximize β hc V).choose_spec
  exact ⟨fun hp => ⟨_,h.1,hp⟩,fun ⟨U,he,hp⟩ => hp.trans_le (h.2 _ he)⟩

theorem regular (hc : IsCutoff c) (h : density β c V ≠ 0) : Paper.Regular V := by
  obtain ⟨U,rfl,hU⟩ := (exists_positive β hc V).mp ((nonneg β hc V).lt_of_ne h.symm)
  exact (wilsonFamily N β hc).regular U hU.ne'

end ChargeLimit.TreeHaar
