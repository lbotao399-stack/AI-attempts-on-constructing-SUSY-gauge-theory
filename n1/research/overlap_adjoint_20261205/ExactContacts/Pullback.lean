import ExactContacts.Sheets

/-!
# Folding the compact profiles back to periodic unit sites

There is no overall cover multiplicity. Every spin doublet has
the original colour and its own subtraction by one.
-/

noncomputable section
open scoped ContDiff ComplexOrder
open LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure.Occupied
namespace ExactContacts.Marked

variable {P : Programme} (X : Auxiliary P) (N : ℕ)
  {f g : (Fin 4 → ℝ) → ℝ}

theorem sampled (s : ContDiff ℝ ∞ f)
    (p : ∀ y (k : Fin 4 → ℤ), f (fun i => y i + k i) = f y)
    (x : Site (X.size N)) :
    ∑ t : Fin 4 → Bool, compactTest X.d_pos s (X.pos N (copySite x t)) = (f (fraction x) : ℂ) := by
  have e (t : Fin 4 → Bool) :
      f (chart X.d (X.pos N (copySite x t))) = f (fraction x) := by
    refine Eq.trans ?_ (p (fraction x) (fun i => if t i then -1 else 0))
    apply congrArg f
    funext i
    rw [chart_copy]
    split <;> simp [sub_eq_add_neg]
  change ∑ t, lifted X.d f (X.pos N (copySite x t)) = _
  simp only [lifted,e,← Complex.ofReal_sum,← Finset.sum_mul,sheet_sum,one_mul]

theorem fold_sum {V : Type} [AddCommMonoid V] [Module ℂ V] (s : ContDiff ℝ ∞ f)
    (p : ∀ y (k : Fin 4 → ℤ), f (fun i => y i + k i) = f y)
    (F : Site (X.size N) → V) :
    ∑ y, compactTest X.d_pos s (X.pos N y) • F (Magnetic.fold y) =
      ∑ x, (f (fraction x) : ℂ) • F x := by
  rw [← (sheets (X.size N)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ∑ b, compactTest X.d_pos s (X.pos N (copySite x b)) •
    F (Magnetic.fold (copySite x b)) = _
  simp only [fold_copy,← Finset.sum_smul,sampled X N s p]

def periodWord {n : ℕ} [NeZero n] (f : (Fin 4 → ℝ) → ℝ) : Bra (Slot n) :=
  ∑ x : Point n, (f (fraction x.1) : ℂ) • mark x

theorem period_word (s : ContDiff ℝ ∞ f)
    (p : ∀ y (k : Fin 4 → ℤ), f (fun i => y i + k i) = f y) :
    weighted X N (compactTest X.d_pos s) = periodWord f := by
  unfold weighted periodWord Point
  rw [Fintype.sum_prod_type (fun x : Site (X.size N) × Fin 3 => (f (fraction x.1) : ℂ) • mark x),
    fold_sum X N s p (fun x => ∑ c, mark (x,c))]
  simp only [Finset.smul_sum]

theorem expand_period {n : ℕ} [NeZero n] (D : Op n) (f g : (Fin 4 → ℝ) → ℝ) :
    gaussian (charge * D) (periodWord f * periodWord g) =
      ∑ x : Point n, ∑ y : Point n, (f (fraction x.1) : ℂ) * (g (fraction y.1) : ℂ) *
          gaussian (charge * D) (mark x * mark y) := by
  simp only [periodWord,Finset.sum_mul_sum,smul_mul_smul_comm,map_sum,map_smul,smul_eq_mul]

end ExactContacts.Marked
