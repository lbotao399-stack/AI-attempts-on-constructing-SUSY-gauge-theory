import SectorGap.Signs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Choosing representatives by the sign of the real part

A uniform lower bound on the real part of the *square* orients the
two scalar values without a choice of square-root branch. No singleton
in the space of sectors is asserted to have positive measure.
-/

noncomputable section
open MeasureTheory Filter Set

namespace SectorGap

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} {A : Set Λ}
    {z : Λ → ℂ} {v w : ℂ} {δ : ℝ}

def Balanced (μ : Measure Λ) (z : Λ → ℂ) (v w : ℂ) : Prop :=
  ∀ f : ℂ → ℂ, Integrable (fun a => f (z a)) μ ∧
    (∫ a, f (z a) ∂μ) = (f v + f w) / 2

theorem Balanced.swap (h : Balanced μ z v w) : Balanced μ z w v :=
  fun f => ⟨(h f).1,by rw [(h f).2,add_comm]⟩

theorem Balanced.scale (h : Balanced μ z v w) (b : ℂ) :
    Balanced μ (fun x => b * z x) (b*v) (b*w) :=
  fun f => h (fun x => f (b * x))

theorem Balanced.half (h : Balanced μ z v w) (ne : v ≠ w) (full : ∀ᵐ x ∂μ, x ∈ A) :
    ∃ S ⊆ {x | x ∈ A ∧ z x = v}, MeasurableSet S ∧ μ.real S = 1/2 := by
  have i : Integrable z μ := (h id).1
  have e : NullMeasurableSet {x | x ∈ A ∧ z x = v} μ := by
    have m := i.aestronglyMeasurable.aemeasurable.nullMeasurable (measurableSet_singleton v)
    apply m.congr
    filter_upwards [full] with x hx
    exact propext (show z x = v ↔ x ∈ A ∧ z x = v from ⟨fun b => ⟨hx,b⟩,And.right⟩)
  obtain ⟨S,sub,ms,k⟩ := e.exists_measurable_subset_ae_eq
  let f : ℂ → ℂ := fun t => if t = v then 1 else 0
  have g : S.indicator (fun _ => (1:ℂ)) =ᵐ[μ] fun x => f (z x) := by
    filter_upwards [k,full] with x a hx
    have u : x ∈ S ↔ z x = v := by
      have b : x ∈ S ↔ x ∈ A ∧ z x = v := Iff.of_eq a
      exact b.trans (and_iff_right hx)
    simp [Set.indicator,u,f]
  have t := integral_congr_ae g
  rw [integral_indicator_const _ ms,(h f).2] at t
  refine ⟨S,sub,ms,?_⟩
  apply Complex.ofReal_injective
  simpa [f,ne.symm,Complex.real_smul] using t

def Oriented (μ : Measure Λ) (A : Set Λ) (z : Λ → ℂ) (δ : ℝ) : Prop :=
  ∃ a ∈ A, ∃ d ∈ A, 0 < (z a).re ∧ (z d).re < 0 ∧ z d = -z a ∧
    (∀ x ∈ A, δ ≤ (z x).re ^ 2 ∧ (0 < (z x).re ↔ z x = z a) ∧
      ((z x).re < 0 ↔ z x = z d)) ∧ Balanced μ z (z a) (z d) ∧
    ∃ S U : Set Λ, MeasurableSet S ∧ MeasurableSet U ∧ Disjoint S U ∧
      S ⊆ {x | x ∈ A ∧ z x = z a} ∧ U ⊆ {x | x ∈ A ∧ z x = z d} ∧
      μ.real S = 1/2 ∧ μ.real U = 1/2

theorem orient (full : ∀ᵐ x ∂μ, x ∈ A) {η : ℂ} (sq : ∀ x ∈ A, z x ^ 2 = η)
    (pos : 0 < δ) (low : δ ≤ η.re) {a d : Λ} (ha : a ∈ A) (hd : d ∈ A)
    (opp : z d = -z a) (law : Balanced μ z (z a) (z d)) : Oriented μ A z δ := by
  have bound (x : Λ) (h : x ∈ A) : δ ≤ (z x).re ^ 2 := by
    have e := low
    rw [← sq x h,pow_two,Complex.mul_re] at e
    nlinarith [sq_nonneg (z x).im]
  have choose : ∃ a ∈ A, ∃ d ∈ A, 0 < (z a).re ∧ (z d).re < 0 ∧
      z d = -z a ∧ Balanced μ z (z a) (z d) := by
    have r : (z d).re = -(z a).re := by rw [opp,Complex.neg_re]
    rcases lt_trichotomy 0 (z a).re with hp | hz | hn
    · exact ⟨a,ha,d,hd,hp,by linarith,opp,law⟩
    · have k := bound a ha
      rw [← hz] at k
      norm_num at k
      exact (pos.not_le k).elim
    · exact ⟨d,hd,a,ha,by linarith,hn,by rw [opp,neg_neg],law.swap⟩
  obtain ⟨i,hi,j,hj,p,n,o,t⟩ := choose
  have ne : z i ≠ z j := fun e => (p.trans_le (le_of_eq (congrArg Complex.re e))).not_le n.le
  obtain ⟨S,s,ms,hs⟩ := t.half ne full
  obtain ⟨U,u,mu,hu⟩ := t.swap.half ne.symm full
  have dis : Disjoint S U := Set.disjoint_left.mpr fun x a b => ne ((s a).2.symm.trans (u b).2)
  refine ⟨i,hi,j,hj,p,n,o,?_,t,S,U,ms,mu,dis,s,u,hs,hu⟩
  intro x hx
  refine ⟨bound x hx,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((sq x hx).trans (sq i hi).symm) with e | e
  · simp [e,p,not_lt.mpr p.le,ne]
  · rw [← o] at e
    simp [e,n,not_lt.mpr n.le,ne.symm]

end SectorGap

#print axioms SectorGap.Balanced.half
#print axioms SectorGap.orient
