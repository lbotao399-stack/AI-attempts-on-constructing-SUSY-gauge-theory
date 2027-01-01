import ExactContacts.Unfold
import ExactContacts.Pullback

/-!
# Nonnegative compact profiles on the physical cover

The value on a unit cell is the sum over the sixteen lifts, with
no extra multiplicity. A single nonzero test value gives a positive
cell profile, even if it happens to lie on the seam.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexOrder
namespace ExactContacts.Marked

def cell (d : ℝ) (f : Test) (x : Fin 4 → ℝ) : ℝ :=
  ∑ s : Sheet, (f (liftPosition d s x)).re

theorem cell_continuous (d : ℝ) (f : Test) : Continuous (cell d f) :=
  continuous_finset_sum _ fun s _ =>
    Complex.continuous_re.comp (f.continuous.comp (continuous_position d s))

variable {d : ℝ} {f : Test} (p : ∀ x, 0 ≤ f x)
include p

theorem cell_nonneg (d : ℝ) (x : Fin 4 → ℝ) : 0 ≤ cell d f x :=
  Finset.sum_nonneg fun _ _ => (Complex.nonneg_iff.mp (p _)).1

theorem real_value (x : E4) : ((f x).re : ℂ) = f x :=
  Complex.ext rfl (Complex.nonneg_iff.mp (p _)).2

theorem active_cell (u : 0 < d) (a : tsupport f ⊆ cube d) (b : f ≠ 0) :
    ∃ t ∈ Set.Icc (0 : Fin 4 → ℝ) 1, 0 < cell d f t := by
  obtain ⟨x,h⟩ : ∃ x, f x ≠ 0 := by
    by_contra! e
    exact b (SchwartzMap.ext e)
  obtain ⟨s,t,m,rfl⟩ := lifts_cover u (a (subset_tsupport f h))
  refine ⟨t,m,Finset.sum_pos' (fun _ _ => (Complex.nonneg_iff.mp (p _)).1)
    ⟨s,Finset.mem_univ _,lt_of_le_of_ne (Complex.nonneg_iff.mp (p _)).1 ?_⟩⟩
  intro e
  apply h
  rw [← real_value p,← e,Complex.ofReal_zero]

variable {P : Programme} (X : Auxiliary P) (N : ℕ)

theorem cell_samples (x : Site (X.size N)) :
    (cell X.d f (fraction x) : ℂ) = ∑ s : Sheet, f (X.pos N (copySite x s)) := by
  simp only [cell,Complex.ofReal_sum,copy_position,real_value p]

theorem weighted_cell : weighted X N f = periodWord (cell X.d f) := by
  rw [weighted,← (sheets (X.size N)).sum_comp,Fintype.sum_prod_type]
  unfold periodWord Point
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ∑ s : Sheet, f (X.pos N (copySite x s)) • ∑ c, mark (Magnetic.fold (copySite x s),c) =
    ∑ c, (cell X.d f (fraction x):ℂ) • mark (x,c)
  simp only [fold_copy,← Finset.sum_smul,← Finset.smul_sum,cell_samples p X N]

end ExactContacts.Marked
