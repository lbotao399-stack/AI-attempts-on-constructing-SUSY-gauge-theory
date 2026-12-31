import Step14ActualNoWrap
namespace Paper.FixedPeriod
open Set Matrix Filter
open scoped Topology SchwartzMap BigOperators
noncomputable section

/-- The same fixed-period selected source limit is uniformly bounded on
independently translated boxes, from actual finite AP source and compact
local estimates. Constants depend on d, arity and tags, never the centers. -/
theorem actual_fixedPeriod_selected_uniform_boxes {ι : Type*} {fl : Filter ι}
    [fl.NeBot] (d : ℝ) (hd : 0<d) (N : ι→ℕ+) (a β : ι→ℝ)
    (c : SU2→ℝ) (Z : ι→Matrix Paper.Field Paper.Field ℂ)
    (G : SourceFamily)
    (hlim : ∀ k l f,Tendsto (fun i=>periodizedProductSource (N:=N i) d (a i) (β i) c (Z i) k l f)
      fl (𝓝 (G k l f)))
    (hl : ∀ (k : ℕ) (l : Fin k→Paper.Field) (K : Set Point),
      IsCompact K → ∃m : ℕ, ∃C : ℝ,0≤C ∧ ∀ f : Fin k→Profile,
        (∀j,tsupport (f j)⊆K) → ‖G k l f‖≤C*∏j,jet m (f j)) :
    ∀ (k : ℕ) (l : Fin k→Paper.Field), ∃m : ℕ,∃C : ℝ,0≤C ∧
      ∀ (v : Fin k→Paper.Space) (f : Fin k→Profile),
        (∀j x,x∈tsupport (f j) → ∀μ,|x 0 μ-v j μ|≤8) →
        ‖G k l f‖≤C*∏j,jet m (f j) := by
  apply fixed_period_source_uniform_boxes d hd G _ hl
  intro k l
  exact periodicNorm_of_tendsto d
    (fun i=>periodizedProductSource (N:=N i) d (a i) (β i) c (Z i) k l)
    (G k l) (fun i=>periodizedProductSource_periodicNorm d (a i) (β i) c (Z i) k l)
    (hlim k l)

/-- On growing physical periods each fixed compact labeled product test is
literally unwrapped eventually. The same cutoff/volume source sequence and
renormalization are used, not a new finite probability law. -/
theorem actual_growingPeriod_eventually_noWrap {ι : Type*} {fl : Filter ι}
    (N : ι→ℕ+) (a β : ι→ℝ) (c : SU2→ℝ)
    (Z : ι→Matrix Paper.Field Paper.Field ℂ)
    (ha : ∀ i,0<a i)
    (hd : Tendsto (fun i=>(N i:ℝ)*a i) fl atTop)
    (k : ℕ) (l : Fin k→Paper.Field) (f : Fin k→Profile)
    (R : ℝ) (hf : ∀ j y,y∈tsupport (f j) → ∀μ,|y 0 μ|≤R) :
    (fun i=>periodizedProductSource (N:=N i) ((N i:ℝ)*a i) (a i) (β i) c (Z i) k l f)
    =ᶠ[fl]
    (fun i=>latticeCorrelation (N:=N i) (a i) (β i) c (Z i) l
      (fun y=>∏ j,f j (fun _=>y j))) := by
  filter_upwards [hd.eventually_gt_atTop (2*R)] with i hi
  apply actual_noWrap_source (N:=N i) (a i) (β i) (ha i) c (Z i) k l f
  intro j y hy μ
  have h := hf j y hy μ
  linarith

#print axioms actual_fixedPeriod_selected_uniform_boxes
#print axioms actual_growingPeriod_eventually_noWrap
end
end Paper.FixedPeriod
