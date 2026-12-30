import RoughHarmonic.Loomis

/-!
# Four successive eliminations on the product torus
-/
namespace RoughHarmonic
variable {I : Type*} [Fintype I]

/-- Each majorant is indexed by the three coordinates transverse to its line. -/
theorem loomis_whitney (f : I → I → I → I → ℝ) (a b c d : I → I → I → ℝ)
    (hf : ∀ x y z w, 0 ≤ f x y z w)
    (ha : ∀ y z w, 0 ≤ a y z w) (hb : ∀ x z w, 0 ≤ b x z w)
    (hc : ∀ x y w, 0 ≤ c x y w) (hd : ∀ x y z, 0 ≤ d x y z)
    (h : ∀ x y z w, f x y z w ^ 3 ≤ a y z w * b x z w * c x y w * d x y z) :
    (∑ w, ∑ z, ∑ y, ∑ x, f x y z w) ^ 3 ≤
      (∑ w, ∑ z, ∑ y, a y z w) * (∑ w, ∑ z, ∑ x, b x z w) *
      (∑ w, ∑ y, ∑ x, c x y w) * (∑ z, ∑ y, ∑ x, d x y z) := by
  have hx (y z w : I) :
      (∑ x, f x y z w) ^ 3 ≤
        a y z w * (∑ x, b x z w) * (∑ x, c x y w) * (∑ x, d x y z) :=
    line_elim _ _ _ _ _ (ha y z w) (fun x => hb x z w) (fun x => hc x y w)
      (fun x => hd x y z) (fun x => h x y z w) (fun x => hf x y z w)
  have hy (z w : I) :
      (∑ y, ∑ x, f x y z w) ^ 3 ≤
        (∑ x, b x z w) * (∑ y, a y z w) * (∑ y, ∑ x, c x y w) * (∑ y, ∑ x, d x y z) := by
    refine line_elim _ _ _ _ _ (Finset.sum_nonneg fun x _ => hb x z w)
      (fun y => ha y z w) (fun y => Finset.sum_nonneg fun x _ => hc x y w)
      (fun y => Finset.sum_nonneg fun x _ => hd x y z) ?_
      (fun y => Finset.sum_nonneg fun x _ => hf x y z w)
    exact fun y => (hx y z w).trans_eq (by ring)
  have hz (w : I) :
      (∑ z, ∑ y, ∑ x, f x y z w) ^ 3 ≤
        (∑ y, ∑ x, c x y w) * (∑ z, ∑ y, a y z w) *
        (∑ z, ∑ x, b x z w) * (∑ z, ∑ y, ∑ x, d x y z) := by
    refine line_elim _ _ _ _ _
      (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => hc x y w)
      (fun z => Finset.sum_nonneg fun y _ => ha y z w)
      (fun z => Finset.sum_nonneg fun x _ => hb x z w)
      (fun z => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => hd x y z) ?_
      (fun z => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => hf x y z w)
    exact fun z => (hy z w).trans_eq (by ring)
  have hw := line_elim (fun w => ∑ z, ∑ y, ∑ x, f x y z w)
    (fun w => ∑ z, ∑ y, a y z w) (fun w => ∑ z, ∑ x, b x z w)
    (fun w => ∑ y, ∑ x, c x y w) (∑ z, ∑ y, ∑ x, d x y z)
    (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun y _ =>
      Finset.sum_nonneg fun x _ => hd x y z)
    (fun w => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun y _ => ha y z w)
    (fun w => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun x _ => hb x z w)
    (fun w => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => hc x y w)
    (fun w => (hz w).trans_eq (by ring))
    (fun w => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun y _ =>
      Finset.sum_nonneg fun x _ => hf x y z w)
  exact hw.trans_eq (by ring)

end RoughHarmonic

#print axioms RoughHarmonic.loomis_whitney
