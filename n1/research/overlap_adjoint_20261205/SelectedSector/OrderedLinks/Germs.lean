import OrderedLinks.Compose

/-! Use the values and jets of any agreeing smooth representative. The same functions realize the full spectral and derivative conclusions. -/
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

theorem germ_price {f g : E → ℝ} (h : priced N 0 D B f)
    (e : f =ᶠ[𝓝 0] g) (c : ContDiff ℝ N g) : priced N 0 D B g :=
  ⟨c,fun i hi => by rw [← (e.iteratedFDeriv ℝ i).eq_of_nhds]; exact h.2 i hi⟩

theorem germ_marked {f g : E → ℝ} (h : marked N 0 t D B f)
    (e : f =ᶠ[𝓝 0] g) (c : ContDiff ℝ N g) : marked N 0 t D B g :=
  ⟨germ_price h.plain e c,fun i lo hi => by
    rw [← (e.iteratedFDeriv ℝ i).eq_of_nhds]
    exact h.active i lo hi⟩

def Family (N : ℕ) (t D : ℝ) (τ : X → G → ℝ) (d : G → G → ℝ)
    (ρ μ M B T : ℝ) (R : Matrix G G ℝ) (φ : X → E → F)
    (U : E → Matrix G G ℝ) (j : E → G → ℝ) : Prop :=
  ∀ x, ∃ (V : F → Matrix G G ℝ) (a : F → G → ℝ),
    V ∘ φ x =ᶠ[𝓝 0] U ∧ a ∘ φ x =ᶠ[𝓝 0] j ∧ (∀ y, (V y).PosDef) ∧
    Precision N 0 t D (τ x) d ρ μ M B T V a R

def Realizes (N : ℕ) (t D : ℝ) (τ : G → ℝ) (d : G → G → ℝ)
    (ρ μ M B T : ℝ) (R : Matrix G G ℝ)
    (U : E → Matrix G G ℝ) (j : E → G → ℝ) : Prop :=
  ∃ (V : E → Matrix G G ℝ) (a : E → G → ℝ),
    V =ᶠ[𝓝 0] U ∧ a =ᶠ[𝓝 0] j ∧ (∀ y, (V y).PosDef) ∧
    Precision N 0 t D τ d ρ μ M B T V a R

theorem anchored (h : Family N t D τ d ρ μ M B T R φ U j)
    (v : ∀ x, speed N 0 1 (A*b x) (φ x)) (z : ∀ x, φ x 0 = 0)
    (ha : 0 ≤ A) (hb : ∀ x, 1 ≤ b x) (atSite : G → X) (one : ∀ i, τ (atSite i) i = 1)
    (i k : G) :
    (∃ f : E → ℝ, f =ᶠ[𝓝 0] (fun y => U y i k) ∧
      marked N 0 t (rate N D A*b (atSite i)) (R i k) f) ∧
    (∃ f : E → ℝ, f =ᶠ[𝓝 0] (fun y => U y k i) ∧
      marked N 0 t (rate N D A*b (atSite i)) (R k i) f) ∧
    (∃ f : E → ℝ, f =ᶠ[𝓝 0] (fun y => j y i) ∧
      priced N 0 (rate N D A*b (atSite i)) (t*T) f) := by
  obtain ⟨V,a,e,g,_,p⟩ := h (atSite i)
  have hd := mul_nonneg ha (zero_le_one.trans (hb (atSite i)))
  obtain ⟨r,c⟩ := p.matrix i k
  have f := p.force i
  rw [one,mul_one] at r c f
  rw [show rate N D A * b (atSite i) = rate N D (A * b (atSite i)) by
    rw [rate,rate,mul_assoc]]
  have a₁ := compose_marked p.rate hd (v (atSite i)) (z _) p.pos.le r
  have a₂ := compose_marked p.rate hd (v (atSite i)) (z _) p.pos.le c
  have a₃ := compose p.rate hd (v (atSite i)) (z _) f
  refine ⟨⟨_,?_,a₁⟩,⟨_,?_,a₂⟩,⟨_,?_,a₃⟩⟩
  · exact e.fun_comp (fun Z => Z i k)
  · exact e.fun_comp (fun Z => Z k i)
  exact g.fun_comp (fun w => w i)

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.germ_price
#print axioms XuGap.OrderedLinks.germ_marked
#print axioms XuGap.OrderedLinks.Family
#print axioms XuGap.OrderedLinks.Realizes
#print axioms XuGap.OrderedLinks.anchored
