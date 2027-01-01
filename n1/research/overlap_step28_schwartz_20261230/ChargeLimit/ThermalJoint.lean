import ChargeLimit.GaugeRateCold

/-! Two independent limits and a compact family of continuous marks. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

abbrev Space (N : ℕ+) := Haar.Links (Free N)
abbrev Mark (N : ℕ+) := ℝ → Space N → ℝ
abbrev both : Filter (ℝ × ℝ) := (atTop : Filter ℝ) ×ˢ 𝓝 0
abbrev punctured : Filter (ℝ × ℝ) := (atTop : Filter ℝ) ×ˢ 𝓝[≠] 0

lemma large : Tendsto Prod.fst both atTop := tendsto_fst
lemma small : Tendsto Prod.snd both (𝓝 0) := tendsto_snd
lemma pos : ∀ᶠ p in both, 0 < p.1 := large.eventually (eventually_gt_atTop 0)
lemma puncture : punctured ≤ both := prod_mono le_rfl nhdsWithin_le_nhds

def Joint (f : Mark N) := Continuous (fun z : ℝ × Space N => f z.1 z.2)

variable {f g : Mark N}

lemma Joint.cont (h : Joint f) : Continuous (fun z : ℝ × Space N => f z.1 z.2) := h

lemma Joint.slice (h : Joint f) (t : ℝ) : Continuous (f t) :=
  h.cont.comp (continuous_const.prodMk continuous_id)

lemma Joint.add (h : Joint f) (k : Joint g) : Joint (fun t F => f t F + g t F) :=
  h.cont.add k.cont

lemma Joint.sub (h : Joint f) (k : Joint g) : Joint (fun t F => f t F - g t F) :=
  h.cont.sub k.cont

lemma Joint.mul (h : Joint f) (k : Joint g) : Joint (fun t F => f t F * g t F) :=
  h.cont.mul k.cont

lemma Joint.const {v : Space N → ℝ} (h : Continuous v) : Joint (fun _ => v) :=
  h.comp continuous_snd

lemma Joint.id (N : ℕ+) : Joint (fun t (_ : Space N) => t) := continuous_fst

lemma uniform {P : ℝ → Space N → Prop}
    (h : ∀ F, ∀ᶠ z : ℝ × Space N in 𝓝 (0,F), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ F, P t F := by
  have ht := isCompact_univ.eventually_forall_of_forall_eventually
    (x₀:=(0:ℝ)) (P:=P) (fun F _ => h F)
  exact ht.mono fun t he F => he F (mem_univ _)

lemma Joint.uniform (hf : Joint f) (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ F, |f t F - f 0 F| < ε := by
  apply Thermal.uniform
  intro F
  have h : Continuous (fun z : ℝ × Space N => |f z.1 z.2 - f 0 z.2|) :=
    (hf.cont.sub ((hf.slice 0).comp continuous_snd)).abs
  exact h.continuousAt.eventually (gt_mem_nhds (by simpa only [sub_self,abs_zero]))

lemma Joint.bounded (hf : Joint f) :
    ∃ M > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ F, |f t F| ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hf.slice 0).continuousOn
  refine ⟨|M|+1,by positivity,?_⟩
  filter_upwards [hf.uniform one_pos] with t ht F
  have h : |f 0 F| ≤ |M| := by simpa using (hM F (mem_univ _)).trans (le_abs_self M)
  have hx := abs_add_le (f t F - f 0 F) (f 0 F)
  rw [sub_add_cancel] at hx
  linarith [ht F]

end ChargeLimit.Thermal
