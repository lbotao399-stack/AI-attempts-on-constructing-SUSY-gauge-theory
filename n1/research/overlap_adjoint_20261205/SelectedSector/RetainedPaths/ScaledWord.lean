import RetainedPaths.Suprema
import SignedRows.ScaledLayers

/-! Apply the original homogeneous weight on the complete exterior output. The supremum may be taken separately over all fields for each weighted output. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)

open ActualWickTablePolynomial851 ActualWickLetterWeight851
variable [Fintype Y] [LinearOrder Y] {B s b h χ : ℝ}

def scaled (h : ℝ) (τ : ∀ i, label A C k i) (x : Ω) (y : Finset Y) :=
  (h:ℂ)^y.card * retained A C k τ x y / (h:ℂ)^n

def envelope (h χ : ℝ) (τ : ∀ i, label A C k i) (y : Finset Y) :=
  ⨆ x : Ω, weight A C k χ τ * ‖scaled A C k h τ x y‖

theorem scaled_sum (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2)
    (x : Ω) (y : Finset Y) :
    HasSum (fun τ => scaled A C k h τ x y)
      (actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
        (A.read x) (fun i j => C.read x i j / (h:ℂ)^2) (List.finRange n) y) := by
  have v := Complex.ofReal_ne_zero.mpr hh.ne'
  have eq := actualTableLetterWeight (fun _ => (Finset.univ : Finset Y).toList)
    (A.read x) (C.read x) (List.finRange n) y (h:ℂ) v
  rw [List.length_finRange] at eq
  have t := ((retained_exact A C k ha hs o p q x y).mul_left ((h:ℂ)^y.card)).div_const ((h:ℂ)^n)
  rw [← eq, mul_div_cancel_left₀ _ (pow_ne_zero _ v)] at t
  exact t

theorem scaled_read (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ) (o : A.cap s)
    (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2)
    (τ : ∀ i, label A C k i) (x : Finset Y → Ω) :
    (∑ y, weight A C k χ τ * ‖scaled A C k h τ (x y) y‖) ≤ price A C k s b h χ τ / h^n := by
  simp only [scaled,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,
    ← Finset.mul_sum,← Finset.sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (charged_read A C k τ ha hh.le hc o q x) (pow_nonneg hh.le _)

theorem envelope_nonneg (ha : 0 ≤ α) (hc : 0 ≤ χ) (h : ℝ) (τ : ∀ i, label A C k i)
    (y : Finset Y) : 0 ≤ envelope A C k h χ τ y :=
  Real.iSup_nonneg (fun _ => mul_nonneg (zero_le_one.trans (weight_ge A C k ha hc τ))
    (norm_nonneg _))

theorem envelope_le (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ) (hs : 0 ≤ s)
    (o : A.cap s) (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (τ : ∀ i, label A C k i) :
    ∑ y, envelope A C k h χ τ y ≤ price A C k s b h χ τ / h^n :=
  sum_sup (fun y x => weight A C k χ τ * ‖scaled A C k h τ x y‖)
    (fun _ _ => mul_nonneg (zero_le_one.trans (weight_ge A C k ha hc τ)) (norm_nonneg _))
    _ (div_nonneg (price_nn A C k hs hh.le b χ τ) (pow_nonneg hh.le _))
    (scaled_read A C k ha hh hc o q τ)

theorem envelope_ge (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ) (o : A.cap s)
    (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (τ : ∀ i, label A C k i) (x : Ω) (y : Finset Y) :
    weight A C k χ τ * ‖scaled A C k h τ x y‖ ≤ envelope A C k h χ τ y := by
  refine le_ciSup (f := fun z => weight A C k χ τ * ‖scaled A C k h τ z y‖) ⟨price A C k s b h χ τ / h^n, ?_⟩ x
  rintro _ ⟨z,rfl⟩
  exact (Finset.single_le_sum (f := fun y => weight A C k χ τ * ‖scaled A C k h τ z y‖)
    (fun _ _ => mul_nonneg (zero_le_one.trans (weight_ge A C k ha hc τ)) (norm_nonneg _))
    (Finset.mem_univ y)).trans (scaled_read A C k ha hh hc o q τ (fun _ => z))

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.scaled
#print axioms XuGap.RetainedPaths.envelope
#print axioms XuGap.RetainedPaths.scaled_sum
#print axioms XuGap.RetainedPaths.scaled_read
#print axioms XuGap.RetainedPaths.envelope_nonneg
#print axioms XuGap.RetainedPaths.envelope_le
#print axioms XuGap.RetainedPaths.envelope_ge
