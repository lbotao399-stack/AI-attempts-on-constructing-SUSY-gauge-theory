import ChargeLimit.JetLogRatio

/-! Pass from the centered secant to its log ratio for varying backgrounds and temperatures. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ThermalJet

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open scoped ContDiff
open Chart (line first second hessian)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : ℝ × X → ℝ} {p : ℝ × X} {n : ℕ}

open LocalHaar (Env entry)
open Asymptotic (size dim)
variable {F Q : ℝ × Links E → ℝ}

variable {Z : ℝ → ℝ → ℝ} {z L g : ℝ → ℝ} {b v : ℝ}

open Thermal (ratioLog ratioLog_limit)

lemma to_log {ι : Type} {l : Filter ι} {Y : ι → ℝ → ℝ} {u : ι → ℝ}
    (hb : 0 < b) (ht : Tendsto u l (𝓝 0))
    (hz : Tendsto (fun i => Y i 0) l (𝓝 b))
    (hv : Tendsto (fun i => quotient (Y i) (u i)) l (𝓝 v)) :
    Tendsto (fun i => changeLog (Y i) (u i)) l (𝓝 (-(v/b))) := by
  have hd : Tendsto (fun i => Y i (u i) - Y i 0) l (𝓝 0) := by
    have hh := hv.mul (ht.pow 2)
    rw [show (0:ℝ)^2 = 0 by norm_num,mul_zero] at hh
    apply hh.congr
    intro i
    by_cases he : u i = 0
    · simp [he]
    exact div_mul_cancel₀ _ (pow_ne_zero _ he)
  have he := hd.add hz
  simp only [sub_add_cancel,zero_add] at he
  have hh := hd.div hz hb.ne'
  rw [zero_div] at hh
  have hw := (hv.div hz hb.ne').neg.mul (ratioLog_limit.comp hh)
  rw [mul_one] at hw
  apply hw.congr'
  filter_upwards [hz.eventually (lt_mem_nhds hb),he.eventually (lt_mem_nhds hb)] with i hi hu
  exact (logarithm (z:=Y i) hi hu).symm

lemma Expansion.congr (h : Expansion Z) {Y : ℝ → ℝ → ℝ}
    (he : ∀ᶠ t : ℝ in 𝓝 0, ∀ β, Z β t = Y β t) : Expansion Y := by
  obtain ⟨M,r,hm,hr,hh⟩ := h
  obtain ⟨d,hd,hg⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨M,min r d,hm,lt_min hr hd,?_⟩
  filter_upwards [hh] with β hb
  obtain ⟨a,b,ha⟩ := hb
  refine ⟨a,b,fun t ht => ?_⟩
  obtain ⟨hu,hv⟩ := lt_min_iff.mp ht
  rw [← hg (show t ∈ ball (0:ℝ) d by simpa [Real.dist_eq]) β,← he.self_of_nhds β]
  exact ha t hu

end ChargeLimit.ThermalJet
