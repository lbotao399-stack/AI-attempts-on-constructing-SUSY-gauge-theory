import ChargeLimit.FitBracket

/-! A canonical right inverse above threshold and strict increase of the first crossing as a function of the requested output. -/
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
open Saddle.Matching (wilsonAt signedAt)
variable {r δ K D U V R a κ : ℝ}
variable {M E F : ℝ} {s : Bool}
variable {p : Channel}
variable {a₀ m d q z x : ℝ} {f : ℝ → ℝ}

def firstCrossing (f : ℝ → ℝ) (a q : ℝ) := sInf (Ici a ∩ f ⁻¹' {q})

lemma AffineBound.first (h : AffineBound f a m z d) (hq : a*m + z + d ≤ q) :
    IsLeast (Ici a ∩ f ⁻¹' {q}) (firstCrossing f a q) := by
  have hc := h.continuous.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_singleton (x:=q))
  obtain ⟨x,hx,he⟩ := h.reach hq
  exact hc.isLeast_csInf ⟨x,hx,he⟩ ⟨a,fun _ hy => hy.1⟩

theorem AffineBound.spec (h : AffineBound f a m z d) (hq : a*m + z + d ≤ q) :
    a ≤ firstCrossing f a q ∧ f (firstCrossing f a q) = q ∧
      firstCrossing f a q ∈ Icc ((q-z-d)/m) ((q-z+d)/m) ∧
      ∀ x, a ≤ x → f x = q → firstCrossing f a q ≤ x := by
  obtain ⟨⟨hx,he⟩,hl⟩ := h.first hq
  exact ⟨hx,he,h.bracket hx he,fun _ hy hf => hl ⟨hy,hf⟩⟩

theorem AffineBound.strict (h : AffineBound f a m z d) :
    StrictMonoOn (firstCrossing f a) (Ici (a*m+z+d)) := by
  intro u hu v hv huv
  obtain ⟨hx,hv',_,_⟩ := h.spec hv
  have h₀ : f a ≤ u := by
    change a*m+z+d ≤ u at hu
    linarith only [hu,(abs_le.mp (h.estimate a le_rfl)).2]
  obtain ⟨x,hx',he⟩ := intermediate_value_Icc hx
    (h.continuous.mono (Icc_subset_Ici_self)) (show u ∈ Icc (f a) (f (firstCrossing f a v))
      from ⟨h₀,hv'.symm ▸ huv.le⟩)
  refine ((h.spec hu).2.2.2 x hx'.1 he).trans_lt (lt_of_le_of_ne hx'.2 ?_)
  intro ht
  rw [ht,hv'] at he
  exact huv.ne he.symm

end ChargeLimit.BoxLaw
