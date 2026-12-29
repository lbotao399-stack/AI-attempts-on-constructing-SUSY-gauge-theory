import XuGap.Sprint80LogRatio

/-! # Passing the same-lattice quotient to the moving argument -/

noncomputable section
open Set Filter Topology
namespace XuGap.Sprint80.Boxes
variable (B : Boxes)

/-- P and A use the same normalization. The arguments of Pn and An are
period exponent, shift index, common depth index, displacement. -/
structure Cutoff where
  P : Family
  A : Family
  Pn : ℕ → ℕ → ℕ → ℝ → ℝ
  An : ℕ → ℕ → ℕ → ℝ → ℝ
  f : Family
  fn : ℕ → ℕ → ℕ → ℝ → ℝ
  limP : ∀ i l, TendstoUniformlyOn (Pn i l) (P i l) atTop B.I
  limA : ∀ i l, TendstoUniformlyOn (An i l) (A i l) atTop B.I
  contP : ∀ i l, ContinuousOn (P i l) B.I
  contA : ∀ i l, ContinuousOn (A i l) B.I
  quotient : ∀ i l x, x ∈ B.I → x ∉ B.bad i l →
    A i l x ≠ 0 ∧ B.r i l x = P i l x / A i l x
  moving : ∀ i l x, x ∈ B.J → f i l x ∈ Icc (x-B.c) (x-1) ∧
    Tendsto (fun j => fn i l j x) atTop (𝓝[B.I] (f i l x))
  cont : ∀ i l, ContinuousOn (f i l) B.J
  inc : ∀ i l, StrictMonoOn (f i l) B.J
  same : ∀ i l j x, x ∈ B.J → An (i+B.k) l j x ≠ 0 →
    An i (l+1) j (fn i l j x) ≠ 0 →
    Pn (i+B.k) l j x / An (i+B.k) l j x =
      Pn i (l+1) j (fn i l j x) / An i (l+1) j (fn i l j x)

namespace Cutoff
variable {B} (d : B.Cutoff)

theorem maps (i l : ℕ) : MapsTo (d.f i l) B.J B.I := by
  intro x hx
  have h := (d.moving i l x hx).1
  exact ⟨(sub_nonneg.mpr hx.1).trans h.1, h.2.trans ((sub_le_self _ zero_le_one).trans hx.2)⟩

theorem shifted (d : B.Cutoff) (hr : B.Ratio) : B.Shift := by
  intro i l
  let F := B.J ∩ (d.f i l ⁻¹' B.bad i (l+1))
  have hF : F.Finite := by
    have hsub : d.f i l '' F ⊆ B.bad i (l+1) := by
      rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    exact ((B.finite _ _).subset hsub).of_finite_image
      ((d.inc i l).injOn.mono inter_subset_left)
  have hc (n m : ℕ) : ContinuousOn (B.r n m) B.I :=
    fun z hz => (hr.deriv n m z hz).continuousAt.continuousWithinAt
  have heq := NativeSchwartz.originalU05RatioShiftLimit851 B.c B.T B.hT B.I
    (B.bad (i+B.k) l ∪ F) ((B.finite _ _).union hF)
    (d.P (i+B.k) l) (d.A (i+B.k) l) (d.P i (l+1)) (d.A i (l+1)) (d.f i l)
    (d.Pn (i+B.k) l) (d.An (i+B.k) l) (d.Pn i (l+1)) (d.An i (l+1)) (d.fn i l)
    (B.r (i+B.k) l) (B.r i (l+1))
    ((d.limP _ _).mono B.sub) ((d.limA _ _).mono B.sub) (d.limP _ _) (d.limA _ _)
    (d.contP _ _) (d.contA _ _)
    (fun x hx => ⟨d.maps i l hx, (d.moving i l x hx).2⟩)
    ((hc _ _).mono B.sub) ((hc _ _).comp (d.cont i l) (d.maps i l))
    (by
      intro x hx hn
      obtain ⟨ha,ha'⟩ := d.quotient (i+B.k) l x (B.sub hx) (fun hb => hn (.inl hb))
      obtain ⟨hb,hb'⟩ := d.quotient i (l+1) _ (d.maps i l hx) (fun hb => hn (.inr ⟨hx,hb⟩))
      exact ⟨ha,hb,ha',hb'⟩)
    (d.same i l)
  exact fun x hx => ⟨d.f i l x, (d.moving i l x hx).1, heq x hx⟩

theorem source (d : B.Cutoff) (he : B.Estimates) (hr : B.Ratio) : B.Source :=
  ⟨he,hr,d.shifted hr⟩

end Cutoff
end XuGap.Sprint80.Boxes

#print axioms XuGap.Sprint80.Boxes.Cutoff.maps
#print axioms XuGap.Sprint80.Boxes.Cutoff.shifted
#print axioms XuGap.Sprint80.Boxes.Cutoff.source
