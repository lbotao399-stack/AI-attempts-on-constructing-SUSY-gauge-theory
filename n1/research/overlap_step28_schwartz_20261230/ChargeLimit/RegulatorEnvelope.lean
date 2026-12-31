import ChargeLimit.AsymptoticEnvelope
import ChargeLimit.Diagonal

/-! Compactness from the dual estimate alone. The same bound passes
to every cofinal restriction, including a common subsequence that
converges on the full uncountable ordered test spaces. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {L : Regulators} {l : Fin k → Paper.Field} {σ : ℕ → ℕ}

theorem Asymptotic.bounded (h : Asymptotic L) : L.Bounded := by
  intro k l f hf
  obtain ⟨p,_,hp⟩ := h l
  have he := hp _ (Submodule.subset_span (Column.ordered f hf)) 1 one_pos
  obtain ⟨B,_,hb⟩ := bound_eventually he
  exact ⟨B,hb⟩

lemma along_lift {z : 𝓢(Bundle k,ℂ) × (ℕ → ℂ)} (hz : z ∈ columns (L.along σ) l) :
    ∃ r, (z.1,r) ∈ columns L l ∧ z.2 = r ∘ σ := by
  induction hz using Submodule.span_induction with
  | mem v hv =>
    change Column _ _ v at hv
    cases hv with
    | ordered f hf => exact ⟨_,Submodule.subset_span (Column.ordered f hf),rfl⟩
    | outside n g hg φ => exact ⟨0,Submodule.subset_span (Column.outside n g hg φ),rfl⟩
  | zero => exact ⟨0,(columns L l).zero_mem,rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨r,hr,ht⟩ := hx
    obtain ⟨s,hs,hu⟩ := hy
    exact ⟨r+s,(columns L l).add_mem hr hs,by rw [Prod.snd_add,ht,hu]; rfl⟩
  | smul t _ _ hx =>
    obtain ⟨r,hr,ht⟩ := hx
    exact ⟨t • r,(columns L l).smul_mem _ hr,by rw [Prod.smul_snd,ht]; rfl⟩

theorem Asymptotic.along (h : Asymptotic L) (hσ : Tendsto σ atTop atTop) :
    Asymptotic (L.along σ) := by
  intro k l
  obtain ⟨p,hp,he⟩ := h l
  refine ⟨p,hp,fun z hz ε hε => ?_⟩
  obtain ⟨r,hr,ht⟩ := along_lift hz
  rw [ht]
  exact hσ.eventually (he _ hr ε hε)

theorem Asymptotic.extract (h : Asymptotic L) (hs : L.Scaling) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (L.along σ).Converges ∧ Envelope (L.along σ).table := by
  obtain ⟨σ,hσ,hc⟩ := Regulators.Bounded.extract h.bounded hs
  exact ⟨σ,hσ,hc,Asymptotic.envelope (h.along hσ.tendsto_atTop) hc⟩

end ChargeLimit.Reconstruction
