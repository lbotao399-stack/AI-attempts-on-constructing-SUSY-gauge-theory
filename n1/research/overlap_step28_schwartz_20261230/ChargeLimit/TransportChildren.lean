import ChargeLimit.TransportExpand

/-! A sufficient criterion before summing the children. The step hypothesis on the invariant family of sections is obtained afterwards. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

variable {ι : Type} [Fintype ι]

structure Children (T : Tower E) (p : Prices) (s : ℕ)
    (F : ι → E (s+1) →ₗ[ℂ] E s) : Prop where
  count : (Fintype.card ι : ℝ) = (p.L s)^4
  sum : ∀ v, T.step s v = ∑ i, F i v
  parent : p.A s ≤ p.B s
  child : p.A (s+1) ≤ p.B s
  ratio : Ratio (p.cost s) (p.L s)
  low : 1/2 ≤ p.H s
  high : p.H s ≤ 2
  read : ∀ i x, ‖(Real.sqrt (p.L s):ℂ) • T.read s (F i (T.raw (s+1) x)) -
      ((p.H s / p.L s ^ 4:ℝ):ℂ) • x‖ ≤ (p.B s / p.L s * ‖x‖) / p.L s ^ 4
  image : ∀ i x, Real.sqrt (p.L s) * ‖F i (T.raw (s+1) x)‖ ≤
    (p.A s * ‖x‖) / p.L s ^ 4
  zero : ∀ i v, T.read (s+1) v = 0 → Expanded (p.B s) (p.L s) ‖v‖ (F i v)

theorem Children.step {F : ι → E (s+1) →ₗ[ℂ] E s} (h : Children T p s F) :
    Step T p s := by
  have hl := h.ratio.lpos
  refine ⟨h.parent,h.child,h.ratio,⟨h.low,h.high,?_⟩,?_,?_⟩
  · intro x
    rw [Tower.matrix,LinearMap.comp_apply,LinearMap.comp_apply,h.sum,map_sum,
      Finset.smul_sum,← leading h.count hl,← Finset.sum_sub_distrib]
    exact aggregate h.count hl fun i => h.read i x
  · intro x
    rw [h.sum]
    exact scaled h.count hl fun i => h.image i x
  intro v hv
  rw [h.sum]
  exact scaled h.count hl fun i => (h.zero i v hv).cost hl

end ChargeLimit.Transport
