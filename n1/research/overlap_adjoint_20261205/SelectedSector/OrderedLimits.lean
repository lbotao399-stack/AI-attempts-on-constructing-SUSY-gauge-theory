import SelectedSector.DensePanel

/-! Cutoff first at fixed period, then period. A cofinal lower
test on one and the same finite scalar suffices. The two filters
are never replaced by a product limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    {f g : D → K → ℂ} {z w : ℂ}

def OrderedLimit (p : Filter D) (c : D → Filter K) (f : D → K → ℂ) (z : ℂ) : Prop :=
  ∃ a : D → ℂ, (∀ᶠ d in p, Tendsto (f d) (c d) (𝓝 (a d))) ∧ Tendsto a p (𝓝 z)

theorem OrderedLimit.add (h : OrderedLimit p c f z) (k : OrderedLimit p c g w) :
    OrderedLimit p c (fun d t => f d t + g d t) (z+w) := by
  obtain ⟨a,ha,ta⟩ := h
  obtain ⟨b,hb,tb⟩ := k
  refine ⟨fun d => a d + b d,?_,ta.add tb⟩
  filter_upwards [ha,hb] with d h₁ h₂ using h₁.add h₂

theorem OrderedLimit.sub (h : OrderedLimit p c f z) (k : OrderedLimit p c g w) :
    OrderedLimit p c (fun d t => f d t - g d t) (z-w) := by
  obtain ⟨a,ha,ta⟩ := h
  obtain ⟨b,hb,tb⟩ := k
  refine ⟨fun d => a d - b d,?_,ta.sub tb⟩
  filter_upwards [ha,hb] with d h₁ h₂ using h₁.sub h₂

theorem OrderedLimit.scale (h : OrderedLimit p c f z) (a : ℂ) :
    OrderedLimit p c (fun d t => a * f d t) (a*z) := by
  obtain ⟨b,hb,tb⟩ := h
  exact ⟨fun d => a * b d,hb.mono fun _ k => k.const_mul a,tb.const_mul a⟩

theorem OrderedLimit.sum {ι : Type*} (s : Finset ι)
    (u : ι → D → K → ℂ) (x : ι → ℂ) (h : ∀ i ∈ s, OrderedLimit p c (u i) (x i)) :
    OrderedLimit p c (fun d t => ∑ i ∈ s, u i d t) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0,Eventually.of_forall fun _ => tendsto_const_nhds,tendsto_const_nhds⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem OrderedLimit.lower (h : OrderedLimit p c f z)
    (a : ∀ ε : ℝ, 0 < ε → ∃ᶠ d in p, ∃ᶠ t in c d, -ε ≤ (f d t).re) :
    0 ≤ z.re := by
  obtain ⟨x,hx,tx⟩ := h
  by_contra! he
  have e : z.re < z.re / 2 := by linarith
  have et := (Complex.continuous_re.continuousAt.tendsto.comp tx).eventually (gt_mem_nhds e)
  obtain ⟨d,hd,hi,ht⟩ := ((a (-(z.re/2)) (by linarith)).and_eventually (hx.and et)).exists
  have hu := (Complex.continuous_re.continuousAt.tendsto.comp hi).eventually (gt_mem_nhds ht)
  obtain ⟨t,hl,hr⟩ := (hd.and_eventually hu).exists
  rw [neg_neg] at hl
  exact (not_lt_of_ge hl) hr

#print axioms XuGap.SelectedSector.OrderedLimit
#print axioms XuGap.SelectedSector.OrderedLimit.add
#print axioms XuGap.SelectedSector.OrderedLimit.sub
#print axioms XuGap.SelectedSector.OrderedLimit.scale
#print axioms XuGap.SelectedSector.OrderedLimit.sum
#print axioms XuGap.SelectedSector.OrderedLimit.lower
end XuGap.SelectedSector
