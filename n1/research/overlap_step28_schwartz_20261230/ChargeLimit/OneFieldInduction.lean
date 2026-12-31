import ChargeLimit.OneFieldStrip

/-! Vacuum separation using only one-field spectral support. After killing a single letter, adjoin it to the local operator and iterate. This does not require joint spectral support on words. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

def Single (W : SectorBase T) : Prop :=
  ∀ (d : Paper.Field) (f : Test), HasCompactSupport (⇑f) →
    Forward W (vec (kinBase W) [(d,f)])

variable {A : Op T} {p : Bool} {r : ℝ}

theorem Single.words (h : Single W) (ha : LocalAt T 0 r p A)
    (hz : A (vacuum (kinBase W)) = 0) (b : Word) (hb : CompactWord b) :
    A (vec (kinBase W) b) = 0 := by
  induction b generalizing A r p with
  | nil => exact hz
  | cons e b ih =>
    rcases e with ⟨d,f⟩
    have hf : HasCompactSupport (⇑f) := compact_head hb
    have hc : CompactWord [(d,f)] := by
      intro e he
      rw [List.mem_singleton] at he
      exact he.symm ▸ hf
    have h₁ := (h d f hf).local_zero ha hz hc
    obtain ⟨n,hn⟩ := supported.exists hf
    have h₂ : LocalAt T 0 (max r n) (xor p (parity d)) (A * T.field d f) :=
      .mul (ha.mono (le_max_left _ _)) ((LocalAt.field d (supported.within hn)).mono
        (le_max_right _ _))
    exact ih h₂ h₁ (compact_tail hb)

lemma compact_total (W : SectorBase T) {x : T.H}
    (h : ∀ b, CompactWord b → ⟪x,(vec (kinBase W) b:T.H)⟫_ℂ = 0) : x = 0 := by
  have he (b : Word) : ⟪x,(vec (kinBase W) b:T.H)⟫_ℂ = 0 :=
    tendsto_nhds_unique ((tendsto_const_nhds (x:=x)).inner (𝕜:=ℂ) (vec_cuts W b))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
        (h _ (truncated_compact i b)).symm))
  apply W.cyclic.eq_of_inner_left ℂ
  intro u hu
  rw [inner_zero_left]
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,rfl⟩ := hy
    rw [← product_word]
    exact he b
  | zero => exact inner_zero_right _
  | add _ _ _ _ h₁ h₂ => rw [inner_add_right,h₁,h₂,add_zero]
  | smul z _ _ ih => rw [inner_smul_right,ih,mul_zero]

theorem Single.separating (h : Single W) (ha : LocalAt T 0 r p A)
    (hz : A (vacuum (kinBase W)) = 0) : A = 0 := by
  obtain ⟨C,hC⟩ := ha.adjoint (kinBase W)
  have he (v : T.domain) : (C v:T.H) = 0 := by
    apply compact_total W
    intro b hb
    rw [hC,h.words ha hz b hb,Submodule.coe_zero,inner_zero_right]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [LinearMap.zero_apply,Submodule.coe_zero]
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [← hC,he,inner_zero_left]

end ChargeLimit.OneField
