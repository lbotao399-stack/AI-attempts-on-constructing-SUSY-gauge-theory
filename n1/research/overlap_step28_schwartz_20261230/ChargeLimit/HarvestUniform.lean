import ChargeLimit.HarvestPair

/-! One logarithmic window and one remainder bound for all twelve ordered transverse choices, in both normalizations. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}
open HardStep (measuredGauge measuredSigned paired mode schurCost coefficient)
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ}

def Readings (c : SU2 → ℝ) (C B : ℝ) :=
  ∀ {N : ℕ+} {β : ℝ}, 4 ≤ N.val → C * Real.log N.val ≤ β →
    1 ≤ β ∧ ∀ i j, i ≠ j →
      |measuredGauge β c i j N 0| ≤ B ∧
      |measuredSigned β c i j N 0 - 2/(3*Real.pi^2) * Real.log N.val| ≤ B ∧
      |β * (coefficient β c i j N / schurCost i j N - 1) -
        2/(3*Real.pi^2) * Real.log N.val| ≤ B

lemma axis_uniform {P : Fin 4 → Fin 4 → ℝ → ℝ → Prop}
    (h : ∀ i j, i ≠ j → ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ P i j C B) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ i j, i ≠ j →
      ∃ U V, U ≤ C ∧ V ≤ B ∧ P i j U V := by
  let E := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
  choose u v _ _ hp using (fun p : E => h p.1.1 p.1.2 p.2)
  obtain ⟨C,hC⟩ := (finite_range u).bddAbove
  obtain ⟨B,hB⟩ := (finite_range v).bddAbove
  refine ⟨max 1 C,max 1 B,lt_max_of_lt_left zero_lt_one,lt_max_of_lt_left zero_lt_one,?_⟩
  intro i j e
  let p : E := ⟨(i,j),e⟩
  exact ⟨u p,v p,(hC (mem_range_self p)).trans (le_max_right _ _),
    (hB (mem_range_self p)).trans (le_max_right _ _),hp p⟩

theorem Setup.readings (T : Setup c) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ Readings c C B := by
  obtain ⟨C,B,hC,hB,h⟩ := axis_uniform (fun i j e => T.estimates (i:=i) (j:=j) e)
  have hs := AxialSchur.slope_pos
  have hp := AxialSchur.scale_pos
  have he : B ≤ B+(B+AxialSchur.slope)*AxialSchur.errorScale := by
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨C,_,hC,hB.trans_le he,?_⟩
  intro N β n hb
  have hr : Band C N β := ⟨by omega,hb⟩
  obtain ⟨P,_,hP,_,h₀⟩ := h 0 1 (by decide)
  refine ⟨(h₀ n (hr.mono hP)).1,?_⟩
  intro i j e
  obtain ⟨U,V,hU,hV,hu⟩ := h i j e
  obtain ⟨_,hg,hh⟩ := hu n (hr.mono hU)
  refine ⟨hg.trans (hV.trans he),hh.trans (hV.trans he),?_⟩
  rw [← AxialSchur.zero (by omega) e]
  exact AxialSchur.convert_scale (by omega) e (hh.trans hV)

end ChargeLimit.BoxLaw
