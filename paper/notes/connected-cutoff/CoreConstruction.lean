import CoreWard
import CorePair
import ChargeCoreAll

/-! # A pair of charges constructed from the conserved current

The scalar vacuum cost and two ordered Ward limits are evaluated on
the original field domain. No charge, weak current limit, graph core,
or action on a vector is assumed. The constructed weak limits hold on
the compact word span for all admissible space and time profiles.
-/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem charges_of_local_ward (hw : IsWightman T) (Ω : T.domain)
    (hΩ : (Ω:T.H) = T.vacuum) (z y : ℂ)
    (hcons : ∀ α (f : 𝓢(Space,ℂ)) (df : Fin 4 → 𝓢(Space,ℂ)),
      (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.supercurrent z y μ (Fin.castAdd 2 α) (df μ) = 0)
    (hb : ∀ α h, IsChargeSequence h → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      (T.mixedRegulated z y h h α α Ω Ω (R,R)).re ≤ C*((R:ℝ)+1))
    {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h)
    (hmixed : ∀ α β (v w : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (T.mixedRegulated z y h h α β (T.word v Ω) (T.word w Ω)) (atTop.curry atTop)
        (𝓝 (2 * ∑ μ, sigma μ α β * ⟪(T.word v Ω:T.H), T.momentum μ (T.word w Ω)⟫_ℂ)))
    (hsame : ∀ α β (v w : List (Field × 𝓢(Space,ℂ))),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (T.sameRegulated z y h h α β (T.word v Ω) (T.word w Ω)) (atTop.curry atTop) (𝓝 0)) :
    ∃ Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H,
      (∀ α (ψ χ : T.domain), ⟪Qstar α ψ,(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),Q α χ⟫_ℂ) ∧
      (∀ α (v : T.domain), (v:T.H) = T.vacuum → Q α v = 0 ∧ Qstar α v = 0) ∧
      (∀ α h, IsChargeSequence h → ∀ ψ χ : T.domain, ψ ∈ T.compactWordDomain Ω →
        χ ∈ T.compactWordDomain Ω →
        Tendsto (fun n => ⟪(ψ:T.H), T.currentReg z y (h n) α χ⟫_ℂ)
          atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ) ∧
        Tendsto (fun n => ⟪(ψ:T.H), T.conjugateReg z y (h n) α χ⟫_ℂ)
          atTop (𝓝 ⟪(ψ:T.H), Qstar α χ⟫_ℂ)) ∧
      ChargeCore Q Qstar (T.compactWordDomain Ω : Set T.domain) ∧
      (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
        2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ) ∧
      (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ = 0) := by
  choose F G H using fun α => hw.compact_charges_all Ω z y α hΩ (hcons α) (hb α)
  obtain ⟨hm,hs⟩ := hw.compact_ward_algebra hh (fun α => (H α).2.2.2)
    (fun α => ((H α).1 h hh).1) (fun α => ((H α).1 h hh).2) hmixed hsame
  choose Q Qstar Hq using fun α =>
    hw.compact_pair_extension hΩ α (F α) (G α) (H α).2.2.2 (fun v => hm α α v v)
  have ha := fun α => (Hq α).2.2
  have hq (α) (v : T.domain) (hv : v ∈ T.compactWordDomain Ω) :
      Q α v = ((F α ⟨v,hv⟩).val:T.H) := (Hq α).1 ⟨v,hv⟩
  have hr (α) (v : T.domain) (hv : v ∈ T.compactWordDomain Ω) :
      Qstar α v = ((G α ⟨v,hv⟩).val:T.H) := (Hq α).2.1 ⟨v,hv⟩
  have hm' : ∀ α β (ψ χ : T.domain), ψ ∈ T.compactWordDomain Ω → χ ∈ T.compactWordDomain Ω →
      ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
        2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ := by
    intro α β ψ χ hp hc
    rw [hr α ψ hp,hr β χ hc,hq β ψ hp,hq α χ hc]
    exact hm α β ⟨ψ,hp⟩ ⟨χ,hc⟩
  have hc := hw.compact_charge_core hΩ ha hm'
  refine ⟨Q,Qstar,ha,?_,?_,hc,hc.extend hm' ?_⟩
  · intro α v hv
    rw [show v = Ω from Subtype.ext (hv.trans hΩ.symm)]
    change Q α (compactVacuum Ω).val = 0 ∧ Qstar α (compactVacuum Ω).val = 0
    rw [(Hq α).1 (compactVacuum Ω),(Hq α).2.1 (compactVacuum Ω),
      (H α).2.1,(H α).2.2.1]
    exact ⟨rfl,rfl⟩
  · intro α g hg ψ χ hp hx
    rw [hq α χ hx,hr α χ hx]
    exact ⟨((H α).1 g hg).1 ⟨ψ,hp⟩ ⟨χ,hx⟩,((H α).1 g hg).2 ⟨ψ,hp⟩ ⟨χ,hx⟩⟩
  · intro α β ψ χ hp hx
    rw [hr α ψ hp,hq β χ hx,hr β ψ hp,hq α χ hx]
    exact hs α β ⟨ψ,hp⟩ ⟨χ,hx⟩

end
end Paper.IsWightman
