import XuGap.Sprint19Precision
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# November (10.18)-(10.19) on the active union

Each column has its own genuine principal compression. A row contributing
to its Gram matrix is summed over the full row set even if the row also
touches a link outside the window. Each index counts one real component.
-/

noncomputable section
namespace XuGap.Sprint19
open Matrix Finset
open scoped Matrix

variable {I G R : Type*}

structure Windows (I G : Type*) where
  loc : I ↪ G
  active : Finset G
  patch : I → Finset G
  center : ∀ i, loc i ∈ patch i
  live : ∀ i, loc i ∈ active

/-- Channel weights have already been applied to both parts of each affine row. -/
structure Rows (G R : Type*) where
  L : R → G → ℝ
  f : R → ℝ

variable [DecidableEq G]

namespace Windows
variable (w : Windows I G)

def origin (i : I) : w.patch i := ⟨w.loc i, w.center i⟩

def coeff (A : Rows G R) (r : R) (x : G) : ℝ :=
  if x ∈ w.active then A.L r x else 0

variable [Fintype R]

def gram (A : Rows G R) (i : I) : Matrix (w.patch i) (w.patch i) ℝ :=
  Matrix.of fun x y => (∑ r, w.coeff A r x * w.coeff A r y) +
    if (x : G) ∉ w.active ∧ x = y then 1 else 0

def source (A : Rows G R) (i : I) (x : w.patch i) : ℝ :=
  ∑ r, w.coeff A r x * A.f r

def col (A : Rows G R) (i : I) (x : w.patch i) : ℝ :=
  (w.gram A i)⁻¹ x (w.origin i)

def entry (A : Rows G R) (i : I) (x : G) : ℝ :=
  if hx : x ∈ w.patch i then w.col A i ⟨x, hx⟩ else 0

def cov (A : Rows G R) : Matrix I I ℝ :=
  Matrix.of fun i j => (w.entry A i (w.loc j) + w.entry A j (w.loc i)) / 2

def mean (A : Rows G R) (i : I) : ℝ :=
  - ∑ x : w.patch i, w.col A i x * w.source A i x

theorem cov_symm (A : Rows G R) : (w.cov A)ᵀ = w.cov A := by
  ext i j
  simp only [cov, transpose_apply, Matrix.of_apply, add_comm]

/-- Local data after one common lift and one common choice of active projections.
Offsets of rows vanishing on the whole active window do not need to agree. -/
structure Agree (A P : Rows G R) : Prop where
  linear : ∀ i r (x : w.patch i), w.coeff A r x = w.coeff P r x
  offset : ∀ i r (x : w.patch i), w.coeff A r x ≠ 0 → A.f r = P.f r

variable {w} {A P : Rows G R}

theorem Agree.gram_eq (h : w.Agree A P) (i : I) : w.gram A i = w.gram P i := by
  ext x y
  simp only [gram, Matrix.of_apply, h.linear i]

theorem Agree.source_eq (h : w.Agree A P) (i : I) : w.source A i = w.source P i := by
  funext x
  apply Finset.sum_congr rfl
  intro r _
  rw [← h.linear i r x]
  by_cases e : w.coeff A r x = 0
  · rw [e, zero_mul, zero_mul]
  · rw [h.offset i r x e]

theorem Agree.col_eq (h : w.Agree A P) (i : I) : w.col A i = w.col P i := by
  unfold col
  rw [h.gram_eq i]

theorem Agree.params (h : w.Agree A P) : w.cov A = w.cov P ∧ w.mean A = w.mean P := by
  constructor
  · ext i j
    simp only [cov, Matrix.of_apply, entry, h.col_eq]
  · funext i
    simp only [mean, h.col_eq, h.source_eq]

end Windows

omit [DecidableEq G] in
theorem col_mul_bound [Fintype G] {M N : Matrix G G ℝ} {K : ℝ}
    (h : ∀ j, ∑ i, |M i j| ≤ K) (l : G) :
    ∑ i, |(M * N) i l| ≤ K * ∑ j, |N j l| := by
  calc
    _ ≤ ∑ i, ∑ j, |M i j| * |N j l| := by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.mul_apply]
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => M i j * N j l) univ
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)

namespace Windows
variable [Fintype R] {w : Windows I G} {A P : Rows G R} {K : ℝ} {ε δ S : I → ℝ}

/-- Sufficient local inputs. All norms are on the indicated principal
compression, never on an inverse of the global array. -/
structure Control (w : Windows I G) (A P : Rows G R) (K : ℝ) (ε δ S : I → ℝ) : Prop where
  nonneg : 0 ≤ K
  invertA : ∀ i, IsUnit (w.gram A i).det
  invertP : ∀ i, IsUnit (w.gram P i).det
  capA : ∀ i, ∑ x : w.patch i, |w.col A i x| ≤ K
  capP : ∀ i (y : w.patch i), ∑ x, |(w.gram P i)⁻¹ x y| ≤ K
  change : ∀ i (y : w.patch i), ∑ x, |(w.gram P i - w.gram A i) x y| ≤ ε i
  shift : ∀ i (x : w.patch i), |w.source A i x - w.source P i x| ≤ δ i
  size : ∀ i (x : w.patch i), |w.source P i x| ≤ S i

namespace Control

variable (h : w.Control A P K ε δ S)
include h

theorem resolvent (i : I) :
    (w.gram A i)⁻¹ - (w.gram P i)⁻¹ =
      (w.gram P i)⁻¹ * ((w.gram P i - w.gram A i) * (w.gram A i)⁻¹) := by
  rw [sub_mul, mul_sub, ← Matrix.mul_assoc, nonsing_inv_mul _ (h.invertP i),
    mul_nonsing_inv _ (h.invertA i), Matrix.one_mul, Matrix.mul_one]

theorem column_price (i : I) :
    ∑ x : w.patch i, |w.col A i x - w.col P i x| ≤ K ^ 2 * ε i := by
  have he : 0 ≤ ε i := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
    (h.change i (w.origin i))
  unfold col
  simp only [← Matrix.sub_apply, h.resolvent i]
  refine (col_mul_bound (h.capP i) (w.origin i)).trans ?_
  rw [show K ^ 2 * ε i = K * (ε i * K) by ring]
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  exact (col_mul_bound (h.change i) _).trans (mul_le_mul_of_nonneg_left (h.capA i) he)

theorem mean_price (i : I) :
    |w.mean A i - w.mean P i| ≤ S i * (K ^ 2 * ε i) + δ i * K := by
  have hs := (abs_nonneg _).trans (h.size i (w.origin i))
  have hd := (abs_nonneg _).trans (h.shift i (w.origin i))
  unfold mean
  rw [neg_sub_neg, abs_sub_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : w.patch i, (S i * |w.col A i x - w.col P i x| + δ i * |w.col A i x|) := by
      apply Finset.sum_le_sum
      intro x _
      rw [show w.col A i x * w.source A i x - w.col P i x * w.source P i x =
          w.source P i x * (w.col A i x - w.col P i x) +
          (w.source A i x - w.source P i x) * w.col A i x by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (h.size i x) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (h.shift i x) (abs_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.column_price i) hs)
        (mul_le_mul_of_nonneg_left (h.capA i) hd)

theorem entry_price [Fintype I] [Fintype G] (i : I) :
    ∑ j, (w.entry A i (w.loc j) - w.entry P i (w.loc j)) ^ 2 ≤ (K ^ 2 * ε i) ^ 2 := by
  let d (x : G) := |w.entry A i x - w.entry P i x|
  have hn (x : G) : 0 ≤ d x := abs_nonneg _
  have he : ∑ x, d x = ∑ x : w.patch i, |w.col A i x - w.col P i x| := by
    rw [← Finset.sum_subset (Finset.subset_univ (w.patch i)) (f := d)
      (fun x _ hx => by simp [d, entry, hx]), Finset.sum_subtype (w.patch i) (fun _ => Iff.rfl)]
    exact Finset.sum_congr rfl fun x _ => by simp [d, entry, x.property]
  have hb : ∑ j, d (w.loc j) ≤ K ^ 2 * ε i := by
    rw [← Finset.sum_map]
    exact (Finset.sum_le_univ_sum_of_nonneg hn).trans (he.le.trans (h.column_price i))
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg (s := univ) (fun j _ => hn (w.loc j))
  simpa only [d, sq_abs] using hs.trans (pow_le_pow_left₀
    (Finset.sum_nonneg fun j _ => hn (w.loc j)) hb 2)

theorem covariance_price [Fintype I] [Fintype G] :
    frobSq (w.cov A - w.cov P) ≤ ∑ i, (K ^ 2 * ε i) ^ 2 := by
  let d (i j : I) := w.entry A i (w.loc j) - w.entry P i (w.loc j)
  have he : ∑ i, ∑ j, d i j ^ 2 ≤ ∑ i, (K ^ 2 * ε i) ^ 2 :=
    Finset.sum_le_sum fun i _ => h.entry_price i
  have ht : ∑ i, ∑ j, d j i ^ 2 ≤ ∑ i, (K ^ 2 * ε i) ^ 2 :=
    Finset.sum_comm.trans_le he
  have hh : 2 * frobSq (w.cov A - w.cov P) ≤
      (∑ i, ∑ j, d i j ^ 2) + ∑ i, ∑ j, d j i ^ 2 := by
    simp only [frobSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.sub_apply, cov, Matrix.of_apply]
    have e := sq_nonneg (d i j - d j i)
    unfold d at *
    linarith only [e]
  linarith only [he, ht, hh]

end Control
end Windows
end XuGap.Sprint19

#print axioms XuGap.Sprint19.Windows.cov_symm
#print axioms XuGap.Sprint19.Windows.Agree.gram_eq
#print axioms XuGap.Sprint19.Windows.Agree.source_eq
#print axioms XuGap.Sprint19.Windows.Agree.col_eq
#print axioms XuGap.Sprint19.Windows.Agree.params
#print axioms XuGap.Sprint19.col_mul_bound
#print axioms XuGap.Sprint19.Windows.Control.resolvent
#print axioms XuGap.Sprint19.Windows.Control.column_price
#print axioms XuGap.Sprint19.Windows.Control.mean_price
#print axioms XuGap.Sprint19.Windows.Control.entry_price
#print axioms XuGap.Sprint19.Windows.Control.covariance_price
