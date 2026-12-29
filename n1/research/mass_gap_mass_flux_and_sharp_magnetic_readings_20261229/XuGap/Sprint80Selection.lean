import XuGap.Sprint80Summable

/-! # One conull selection and every subsequent physical reading -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace XuGap.Sprint80.Boxes

variable (B : Boxes)

/-- The period exponents f already include the displacement-dependent thinning. -/
structure Selected (x : ℝ) (f : ℕ → ℕ) : Prop where
  mono : StrictMono f
  mem : x ∈ B.J
  regular : x ∈ B.good
  bounded : ∃ b : ℕ, ∀ n, B.H (f n) 0 x < b
  series : ∀ l, Summable fun n => |B.e (f n) l x|

/-- One further cutoff limit at each retained period. The coefficients may
vary with the refinement. Only the derivative of the original shift-zero
ratio and its trace factor are fixed. -/
structure Reading (x : ℝ) (f : ℕ → ℕ) (m a : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < a n
  trace : ∀ n, HasDerivAt (B.r (f n) 0)
    (-4 * B.κ (f n) 0 x * vol (f n) * (-m n / a n) * B.r (f n) 0 x) x

namespace Selected
variable {B} {x : ℝ} {f : ℕ → ℕ} (q : B.Selected x f)
include q

theorem refine {j : ℕ → ℕ} (hj : StrictMono j) : B.Selected x (f ∘ j) := by
  obtain ⟨b,hb⟩ := q.bounded
  exact ⟨q.mono.comp hj, q.mem, q.regular, ⟨b,fun n => hb (j n)⟩,
    fun l => (q.series l).comp_injective hj.injective⟩

theorem zero (l : ℕ) : Tendsto (fun n => B.e (f n) l x) atTop (𝓝 0) :=
  (tendsto_zero_iff_abs_tendsto_zero _).mpr (q.series l).tendsto_atTop_zero

/-- Even the initial representatives m tend to zero along the entire
bounded-deficit refinement. Compactness controls a without presupposing a
single limit for it. -/
theorem flux (h : B.Source) : Tendsto (fun n => B.m (f n) 0 x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hn
  obtain ⟨j,hj,hbad⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ n in atTop, ¬ dist (B.m (f n) 0 x) 0 < ε from
      not_eventually.mp hn)
  obtain ⟨b,hb⟩ := q.bounded
  obtain ⟨k,hM,A,hk,_,hA,hm,ha⟩ := h.compact b (f ∘ j) (fun _ => 0) (fun _ => x)
    (q.mono.comp hj) (fun n => ⟨q.regular, (hb (j n)).le⟩)
  have hz := NativeSchwartz.originalU05Energy_density_zero851
    (fun n => B.e (f (j (k n))) 0 x) (fun n => B.m (f (j (k n))) 0 x)
    (fun n => B.a (f (j (k n))) 0 x) hM A hm ha hA
    ((q.refine (hj.comp hk)).zero 0) (fun _ => rfl)
  subst hM
  obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp hm ε hε).exists
  exact hbad (k n) hn'

theorem identify (h : B.Source) {m a : ℕ → ℝ} (w : B.Reading x f m a) (n : ℕ) :
    B.e (f n) 0 x = -m n / a n := by
  have hr := h.positive (f n) 0 x q.regular.1
  have hk := B.hp.trans_le (h.coeff (f n) 0 x q.regular.1).1
  have hd := (h.deriv (f n) 0 x q.regular.1).unique (w.trace n)
  rw [h.trace (f n) 0 x q.regular.1 (q.regular.2 _ _) hr] at hd
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hk.ne') (vol_pos _).ne')
    (mul_right_cancel₀ hr.ne' hd)

/-- No separate hypothesis on the flux limit is required. -/
theorem readingZero (h : B.Source) {m a : ℕ → ℝ} (w : B.Reading x f m a)
    {A : ℝ} (ha : Tendsto a atTop (𝓝 A)) : Tendsto m atTop (𝓝 0) := by
  have ht := (ha.mul (q.zero 0)).neg
  rw [mul_zero, neg_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change -(a n * B.e (f n) 0 x) = m n
  rw [q.identify h w, mul_div_cancel₀ _ (w.pos n).ne', neg_neg]

end Selected

namespace Source
variable {B} (h : B.Source)
include h

/-- The construction's exceptional set may depend on the deterministic s.
There is no intersection over all possible sequences. -/
theorem select :
    ∃ s, B.Budget s ∧ ∀ᵐ x ∂B.inner,
      ∃ t, StrictMono t ∧ B.Selected x (s ∘ t) := by
  obtain ⟨s, hs⟩ := h.budget
  refine ⟨s,hs,?_⟩
  filter_upwards [h.pointSeries hs, h.deficit s, ae_restrict_mem measurableSet_Icc,
    ae_mono B.inner_le B.ae_good] with x hx hd hJ hg
  obtain ⟨b,t,ht,hb⟩ := hd
  exact ⟨t,ht,hs.mono.comp ht,hJ,hg,⟨b,hb⟩,fun l => (hx l).comp_injective ht.injective⟩

theorem forConstruction (G : (ℕ → ℕ) → ℝ → Prop)
    (hg : ∀ s, B.Budget s → ∀ᵐ x ∂B.inner, G s x) :
    ∃ s, B.Budget s ∧ ∀ᵐ x ∂B.inner, G s x ∧
      ∃ t, StrictMono t ∧ B.Selected x (s ∘ t) ∧
        Tendsto (fun n => B.m (s (t n)) 0 x) atTop (𝓝 0) := by
  obtain ⟨s,hs,ha⟩ := h.select
  refine ⟨s,hs,?_⟩
  filter_upwards [hg s hs, ha] with x hx ht
  obtain ⟨t,hm,q⟩ := ht
  exact ⟨hx,t,hm,q,q.flux h⟩

end Source
end XuGap.Sprint80.Boxes

#print axioms XuGap.Sprint80.Boxes.Selected.refine
#print axioms XuGap.Sprint80.Boxes.Selected.zero
#print axioms XuGap.Sprint80.Boxes.Selected.flux
#print axioms XuGap.Sprint80.Boxes.Selected.identify
#print axioms XuGap.Sprint80.Boxes.Selected.readingZero
#print axioms XuGap.Sprint80.Boxes.Source.select
#print axioms XuGap.Sprint80.Boxes.Source.forConstruction
