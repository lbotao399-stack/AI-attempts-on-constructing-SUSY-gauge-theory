import ChargeLimit.IntrinsicFixed
import ChargeLimit.LocalDecode
import ChargeLimit.Track

/-! A finite linear stencil in one open chamber patch, at a
single order k. The weights may depend on the resolution. -/
noncomputable section
open Paper Filter FourierTransform
open scoped SchwartzMap Topology FourierTransform
namespace ChargeLimit.Intrinsic
open Physical Ordered Tubes Born
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested nested_iff nested_of_limits Track)
variable {k : ℕ} {D E : Data} {L K : Regulators} {B : TestFamily} {P : Patch k}
variable {z y w : ℂ} {F G : Data → ℂ}

abbrev Query (k : ℕ) := (Fin k → Paper.Field) × Reconstruction.Index
abbrev Stencil (k : ℕ) := Query k →₀ ℂ

def raw (P : Patch k) (D : Data) (a : Query k) : ℂ := P.values a.1 D a.2

def combine (P : Patch k) (D : Data) : Stencil k →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (raw P D)

def accessible (P : Patch k) : Submodule ℂ (Data → ℂ) where
  carrier := {F | ∃ b : ℕ → Stencil k, ∀ D : Data, Envelope D →
    Tendsto (fun n => combine P D (b n)) atTop (𝓝 (F D))}
  zero_mem' := ⟨fun _ => 0,fun _ _ => by simp⟩
  add_mem' := by
    rintro F G ⟨b,hb⟩ ⟨c,hc⟩
    exact ⟨fun n => b n + c n,fun D hd => by
      simp only [map_add,Pi.add_apply]
      exact (hb D hd).add (hc D hd)⟩
  smul_mem' := by
    rintro t F ⟨b,hb⟩
    exact ⟨fun n => t • b n,fun D hd => by
      simp only [map_smul,Pi.smul_apply]
      exact (hb D hd).const_smul t⟩

theorem accessible_momentum (P : Patch k) (l : Fin k → Paper.Field) (φ : 𝓢(Bundle k,ℂ)) :
    (fun D : Data => D.momentum l φ) ∈ accessible P := by
  obtain ⟨q,hq⟩ := P.formula l φ
  refine ⟨fun n => (q n).mapDomain (Prod.mk l),fun D hd => ?_⟩
  simp only [combine,Finsupp.linearCombination_mapDomain]
  exact hq D hd

lemma accessible_eq (h : F ∈ accessible P) (he : ∀ D, Envelope D → F D = G D) :
    G ∈ accessible P := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun D hd => (he D hd) ▸ hb D hd⟩

end ChargeLimit.Intrinsic
