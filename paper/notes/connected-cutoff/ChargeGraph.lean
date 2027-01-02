import Paper.Target
import Mathlib.Order.Filter.Curry

/-! The two weak charge identities extend from a simultaneous graph core.
Only the regulated operators act within the common domain. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

/-- Joint graph approximation on the original field domain. -/
def ChargeCore (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H) (E : Set T.domain) : Prop :=
  ∀ ψ : T.domain, ∃ f : ℕ → T.domain, (∀ n, f n ∈ E) ∧
    Tendsto (fun n => (f n : T.H)) atTop (𝓝 (ψ:T.H)) ∧
    (∀ α, Tendsto (fun n => Q α (f n)) atTop (𝓝 (Q α ψ))) ∧
    (∀ α, Tendsto (fun n => Qstar α (f n)) atTop (𝓝 (Qstar α ψ))) ∧
    ∀ μ, Tendsto (fun n => T.momentum μ (f n)) atTop (𝓝 (T.momentum μ ψ))

namespace ChargeCore

theorem extend {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H} {E : Set T.domain}
    (h : ChargeCore Q Qstar E)
    (hm : ∀ α β (ψ χ : T.domain), ψ ∈ E → χ ∈ E →
      ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
        2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ)
    (hs : ∀ α β (ψ χ : T.domain), ψ ∈ E → χ ∈ E →
      ⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ = 0) :
    (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ) ∧
    (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ = 0) := by
  constructor
  · intro α β ψ χ
    obtain ⟨f,hf,hψ,hq,hb,_⟩ := h ψ
    obtain ⟨g,hg,_,hr,hc,hp⟩ := h χ
    have hl := ((hb α).inner (𝕜:=ℂ) (hc β)).add ((hq β).inner (𝕜:=ℂ) (hr α))
    have hk : Tendsto (fun n => 2 * ∑ μ, sigma μ α β * ⟪(f n:T.H), T.momentum μ (g n)⟫_ℂ)
        atTop (𝓝 (2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ)) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun μ _ =>
        tendsto_const_nhds.mul (hψ.inner (hp μ)))
    exact tendsto_nhds_unique (hl.congr (fun n => hm α β (f n) (g n) (hf n) (hg n))) hk
  · intro α β ψ χ
    obtain ⟨f,hf,_,_,hb,_⟩ := h ψ
    obtain ⟨g,hg,_,hr,_,_⟩ := h χ
    have hl := ((hb α).inner (𝕜:=ℂ) (hr β)).add ((hb β).inner (𝕜:=ℂ) (hr α))
    exact tendsto_nhds_unique (hl.congr (fun n => hs α β (f n) (g n) (hf n) (hg n)))
      tendsto_const_nhds

end ChargeCore

/-- Each fixed outer radius allows its own weak-limit threshold for the inner radius. -/
theorem charge_iterated_limit {F : ℕ × ℕ → ℂ} {f : ℕ → ℂ} {z : ℂ}
    (hi : ∀ i, Tendsto (fun n => F (i,n)) atTop (𝓝 (f i)))
    (ho : Tendsto f atTop (𝓝 z)) : Tendsto F (atTop.curry atTop) (𝓝 z) := by
  intro s hs
  obtain ⟨t,ht,ho',hz⟩ := mem_nhds_iff.mp hs
  exact (ho.eventually (ho'.mem_nhds hz)).mono fun i hti =>
    ((hi i).eventually (ho'.mem_nhds hti)).mono fun n htn => ht htn

theorem charge_filter_neBot : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
  constructor
  intro h
  have he : (∅ : Set (ℕ × ℕ)) ∈ (atTop : Filter ℕ).curry atTop := by rw [h]; simp
  rw [mem_curry_iff] at he
  obtain ⟨i,hi⟩ := he.exists
  obtain ⟨n,hn⟩ := hi.exists
  exact hn

/-- The weak regulator runs first at a fixed outer radius. Its two test
vectors remain in the field domain. The outer approximations act on fixed
vectors and converge in norm. -/
theorem regulated_charge_limit (Q Qstar : T.domain →ₗ[ℂ] T.H)
    (ha : ∀ ψ χ : T.domain, ⟪Qstar ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q χ⟫_ℂ)
    (J : ℕ → T.domain →ₗ[ℂ] T.domain)
    (hw : ∀ ψ χ : T.domain, Tendsto (fun n => ⟪(ψ:T.H), (J n χ:T.H)⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H), Q χ⟫_ℂ))
    (ψ χ : T.domain) (V W : ℕ → T.domain) {X Y : T.H}
    (hx : Tendsto (fun i => (V i:T.H)) atTop (𝓝 X))
    (hy : Tendsto (fun i => (W i:T.H)) atTop (𝓝 Y)) :
    Tendsto (fun r : ℕ × ℕ =>
      ⟪(ψ:T.H), (J r.2 (V r.1):T.H)⟫_ℂ + ⟪(W r.1:T.H), (J r.2 χ:T.H)⟫_ℂ)
      (atTop.curry atTop) (𝓝 (⟪Qstar ψ, X⟫_ℂ + ⟪Y, Q χ⟫_ℂ)) := by
  refine charge_iterated_limit (f:=fun i =>
    ⟪Qstar ψ, (V i:T.H)⟫_ℂ + ⟪(W i:T.H), Q χ⟫_ℂ) ?_ ?_
  · intro i
    rw [ha]
    exact (hw ψ (V i)).add (hw (W i) χ)
  · exact (tendsto_const_nhds.inner hx).add (hy.inner tendsto_const_nhds)

/-- The finite linear span of actual compactly smeared field words. -/
def QuantumTheory.compactWordDomain (T : QuantumTheory) (Ω : T.domain) :
    Submodule ℂ T.domain :=
  Submodule.span ℂ {ψ : T.domain | ∃ w : List (Field × 𝓢(Space,ℂ)),
    (∀ p ∈ w, HasCompactSupport p.2) ∧ ψ = T.word w Ω}

theorem strong_on_compact_words (Ω : T.domain)
    (F : ℕ → T.domain →ₗ[ℂ] T.domain) (Q : T.domain →ₗ[ℂ] T.H)
    (h : ∀ w : List (Field × 𝓢(Space,ℂ)), (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (fun i => (F i (T.word w Ω):T.H)) atTop (𝓝 (Q (T.word w Ω))))
    (ψ : T.domain) (hψ : ψ ∈ T.compactWordDomain Ω) :
    Tendsto (fun i => (F i ψ:T.H)) atTop (𝓝 (Q ψ)) := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    exact h w hw
  | zero => simp
  | add x y _ _ hx hy => simpa using hx.add hy
  | smul a x _ hx => simpa using hx.const_smul a

end
end Paper
