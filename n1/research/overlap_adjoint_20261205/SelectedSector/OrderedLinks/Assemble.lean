import OrderedLinks.Germs

/-! A single smooth positive representative suffices. Replace each of its derivative estimates with the bound obtained at the corresponding endpoint. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open HeldChart (speed)
open WindowJets (marked)
open WickJets (priced)
open ColumnWeights (Precision)
open Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G X : Type} [Fintype G] [DecidableEq G]
    {N : ℕ} {t D A ρ μ M B T : ℝ} {d : G → G → ℝ} {R : Matrix G G ℝ}
    {φ : X → E → F} {b : X → ℝ} {τ : X → G → ℝ}
    {U : E → Matrix G G ℝ} {j : E → G → ℝ}

theorem assemble (h : Family N t D τ d ρ μ M B T R φ U j)
    (v : ∀ x, speed N 0 1 (A*b x) (φ x)) (z : ∀ x, φ x 0 = 0)
    (ha : 0 ≤ A) (hb : ∀ x, 1 ≤ b x) (atSite : G → X) (one : ∀ i, τ (atSite i) i = 1)
    (x : X) :
    Realizes N t (rate N D A) (b ∘ atSite) d ρ μ M B T R U j := by
  obtain ⟨V,a,e,g,pos,p⟩ := h x
  obtain ⟨L,hL,l⟩ := p.center
  have e₀ : (V ∘ φ x) 0 = V 0 := by rw [Function.comp_apply,z]
  refine ⟨V ∘ φ x,a ∘ φ x,e,g,fun y => pos _,p.geometry,p.decay,p.floor,p.high,
    p.pos,p.small,rate_nn _ p.rate ha,fun i => hb _,p.constant,?_,?_,
    ⟨L,hL,?_⟩,p.price,?_,?_⟩
  · rw [e₀]
    exact p.lower
  · rw [e₀]
    exact p.upper
  · rw [e₀]
    exact l
  · intro i k
    obtain ⟨⟨_,r,m⟩,⟨_,s,n⟩,_⟩ := anchored h v z ha hb atSite one i k
    have d₁ := (p.matrix i k).1.plain.1.comp (v x).1
    have d₂ := (p.matrix i k).2.plain.1.comp (v x).1
    exact ⟨germ_marked m (r.trans (e.symm.fun_comp (fun Z => Z i k))) d₁,
      germ_marked n (s.trans (e.symm.fun_comp (fun Z => Z k i))) d₂⟩
  intro i
  obtain ⟨_,r,m⟩ := (anchored h v z ha hb atSite one i i).2.2
  exact germ_price m (r.trans (g.symm.fun_comp (fun w => w i))) ((p.force i).1.comp (v x).1)

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.assemble
