import ChargeLimit.PatchDensity
import ChargeLimit.LatticeCompact

/-! A bound for finite combinations of the literal signed
correlations. Only a limsup estimate is needed. In particular
a finite lattice need not admit a spectral continuation. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {L : Regulators} {l : Fin k → Paper.Field}

inductive Column (L : Regulators) (l : Fin k → Paper.Field) :
    𝓢(Bundle k,ℂ) × (ℕ → ℂ) → Prop
  | ordered (f : 𝓢(Points k,ℂ)) (hf : TimeOrdered f) :
      Column L l ((wick_test l hf).choose,L.correlation l f)
  | outside (n : ℕ) (g : Test) (hg : ∀ x ∈ allowed n, g x = 0) (φ : 𝓢(Bundle k,ℂ)) :
      Column L l (multiplier (tailSum k n) g φ,0)

def columns (L : Regulators) (l : Fin k → Paper.Field) :=
  Submodule.span ℂ {z | Column L l z}

def Estimate (L : Regulators) (l : Fin k → Paper.Field) (p : Seminorm ℂ 𝓢(Bundle k,ℂ)) : Prop :=
  ∀ z ∈ columns L l, ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ‖z.2 m‖ ≤ p z.1 + ε

def Asymptotic (L : Regulators) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field), ∃ p : Seminorm ℂ 𝓢(Bundle k,ℂ), Continuous p ∧ Estimate L l p

lemma lift_sample (h : L.Converges) {z : 𝓢(Bundle k,ℂ) × ℂ}
    (hz : z ∈ Submodule.span ℂ {u | Sample L.table l u}) :
    ∃ r, (z.1,r) ∈ columns L l ∧ Tendsto r atTop (𝓝 z.2) := by
  induction hz using Submodule.span_induction with
  | mem v hv =>
    change Sample _ _ v at hv
    cases hv with
    | ordered f hf =>
      exact ⟨_,Submodule.subset_span (Column.ordered f hf),h.limit l f hf⟩
    | outside n g hg φ =>
      exact ⟨0,Submodule.subset_span (Column.outside n g hg φ),tendsto_const_nhds⟩
  | zero => exact ⟨0,(columns L l).zero_mem,tendsto_const_nhds⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨r,hr,ht⟩ := hx
    obtain ⟨s,hs,hu⟩ := hy
    exact ⟨r+s,(columns L l).add_mem hr hs,ht.add hu⟩
  | smul t _ _ hx =>
    obtain ⟨r,hr,ht⟩ := hx
    exact ⟨t • r,(columns L l).smul_mem _ hr,ht.const_smul t⟩

theorem Asymptotic.envelope (h : Asymptotic L) (hc : L.Converges) : Envelope L.table := by
  intro k l
  obtain ⟨p,hp,he⟩ := h l
  refine ⟨p,hp,fun z hz => ?_⟩
  obtain ⟨r,hr,ht⟩ := lift_sample hc hz
  exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto ht.norm (he _ hr ε hε)

lemma column_limit (h : L.Converges) (he : Envelope L.table)
    {z : 𝓢(Bundle k,ℂ) × (ℕ → ℂ)} (hz : z ∈ columns L l) :
    Tendsto z.2 atTop (𝓝 (L.table.momentum l z.1)) := by
  have hp := envelope_iff.mp he l
  induction hz using Submodule.span_induction with
  | mem v hv =>
    change Column _ _ v at hv
    cases hv with
    | ordered f hf =>
      change Tendsto (L.correlation l f) _ (𝓝 (L.table.momentum l ((wick_test l hf).choose)))
      rw [← (wick_test l hf).choose_spec _ hp.cuts,← hp.ordered _ hf]
      exact h.limit l f hf
    | outside n g hg φ =>
      simp only [hp.cuts _ _ hg]
      exact tendsto_const_nhds
  | zero =>
    simp only [Prod.fst_zero,map_zero]
    exact tendsto_const_nhds
  | add _ _ _ _ hx hy =>
    simp only [Prod.fst_add,map_add]
    exact hx.add hy
  | smul z _ _ hx =>
    simp only [Prod.smul_fst,map_smul]
    exact hx.const_smul z

theorem asymptotic_iff (h : L.Converges) : Asymptotic L ↔ Envelope L.table := by
  refine ⟨fun ha => ha.envelope h,?_⟩
  intro he k l
  let F := L.table.momentum l
  refine ⟨F.toLinearMap.toSeminorm,F.continuous.norm,fun z hz ε hε => ?_⟩
  exact (column_limit h he hz).norm.eventually
    (ge_mem_nhds (show ‖F z.1‖ < ‖F z.1‖ + ε from lt_add_of_pos_right _ hε))

end ChargeLimit.Reconstruction
