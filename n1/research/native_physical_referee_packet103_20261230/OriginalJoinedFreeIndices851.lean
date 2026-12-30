import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Original Joined §2(4), exact root-summed count generalized to
one fixed distinguished measured anchor and any fixed number of
other actual free indices. Row/column probabilities are the original
centered-box physical weights; the analytic complete source generator
and original protected/failed owner bounds remain upstream. -/
noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
namespace Overlap.SeaMass.JoinedFree

variable {X Y : Type*} [Fintype X] [Fintype Y]

def rootedTransport (k : ℕ) (w : Y → X → ℝ)
    (cost : X → (Fin k → X) → ℝ) (y : Y) (ys : Fin k → Y) : ℝ :=
  ∑ x : X, ∑ xs : Fin k → X,
    w y x * cost x xs * ∏ i : Fin k, w (ys i) (xs i)

theorem sum_other_roots (k : ℕ) (w : Y → X → ℝ)
    (cost : X → (Fin k → X) → ℝ) (y : Y) :
    (∑ ys : Fin k → Y, rootedTransport k w cost y ys) =
      ∑ x : X, w y x * ∑ xs : Fin k → X,
        cost x xs * ∏ i : Fin k, ∑ z : Y, w z (xs i) := by
  classical
  have hp (xs : Fin k → X) :
      (∑ ys : Fin k → Y, ∏ i : Fin k, w (ys i) (xs i)) =
        ∏ i : Fin k, ∑ z : Y, w z (xs i) := by
    rw [← Fintype.piFinset_univ]
    exact Finset.sum_prod_piFinset (Finset.univ : Finset Y) (fun i z => w z (xs i))
  unfold rootedTransport
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro xs _
  rw [← Finset.mul_sum,hp]
  ring

theorem rooted_transport_bound (k : ℕ) (w : Y → X → ℝ)
    (cost : X → (Fin k → X) → ℝ) (R C B : ℝ)
    (_hR : 0 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hw : ∀ y x, 0 ≤ w y x) (hc : ∀ x xs, 0 ≤ cost x xs)
    (hrow : ∀ y, (∑ x : X, w y x) ≤ R)
    (hcol : ∀ x, (∑ y : Y, w y x) ≤ C)
    (hroot : ∀ x, (∑ xs : Fin k → X, cost x xs) ≤ B) (y : Y) :
    (∑ ys : Fin k → Y, rootedTransport k w cost y ys) ≤ R*B*C^k := by
  rw [sum_other_roots]
  have hp (xs : Fin k → X) : (∏ i : Fin k, ∑ z : Y, w z (xs i)) ≤ C^k := by
    calc
      _ ≤ ∏ _i : Fin k,C := Finset.prod_le_prod
        (fun i _ => Finset.sum_nonneg fun z _ => hw z (xs i)) (fun i _ => hcol (xs i))
      _ = _ := by simp
  calc
    _ ≤ ∑ x : X,w y x * ∑ xs : Fin k → X, cost x xs*C^k := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw y x)
      exact Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left (hp xs) (hc x xs)
    _ = ∑ x : X, w y x*((∑ xs : Fin k → X,cost x xs)*C^k) := by
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ x : X, w y x*(B*C^k) := by
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hroot x) (pow_nonneg hC k)) (hw y x)
    _ = (∑ x : X,w y x)*(B*C^k) := by rw [Finset.sum_mul]
    _ ≤ R*(B*C^k) := mul_le_mul_of_nonneg_right (hrow y) (by positivity)
    _ = _ := by ring

/-- Physical measured factor L^(3/2) on every free index. -/
def measuredScale (L : ℝ) : ℝ := L*Real.sqrt L

def originalMeasuredWeight (L : ℝ) (w : Y → X → ℝ) : Y → X → ℝ :=
  fun y x => measuredScale L * w y x

theorem measuredScale_sq (L : ℝ) (hL : 0 ≤ L) : measuredScale L ^2=L^3 := by
  unfold measuredScale
  rw [mul_pow,Real.sq_sqrt hL]
  ring

theorem measured_scale_col (L : ℝ) (hL : 1≤L) :
    0≤measuredScale L/L^4 ∧ measuredScale L/L^4≤1 := by
  have hLp : 0<L := by linarith
  have hs : Real.sqrt L≤L := by
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  constructor
  · unfold measuredScale; positivity
  · apply (div_le_iff₀ (by positivity : 0<L^4)).mpr
    unfold measuredScale
    have h1 := mul_le_mul_of_nonneg_left hs hLp.le
    have h2 : L*L≤L^4 := by nlinarith [sq_nonneg (L-1)]
    linarith

/-- Exact counted factor at every fixed free-index number k+1,
before using a physical odd open end or the d≥2 saving. -/
theorem measured_exact_root_factor (k : ℕ) (L B : ℝ)
    (hL : 1≤L) (hB : 0≤B) (w : Y → X → ℝ)
    (cost : X → (Fin k → X) → ℝ)
    (hw : ∀ y x, 0≤w y x) (hc : ∀ x xs, 0≤cost x xs)
    (hrow : ∀ y, ∑ x : X,w y x=1)
    (hcol : ∀ x, ∑ y : Y,w y x=1/L^4)
    (hroot : ∀ x, (∑ xs : Fin k → X,cost x xs)≤B) (y : Y) :
    (∑ ys : Fin k → Y,rootedTransport k (originalMeasuredWeight L w) cost y ys)≤
      measuredScale L * B * (measuredScale L/L^4)^k := by
  have hLp : 0<L := by linarith
  have hg : 0≤measuredScale L := by unfold measuredScale; positivity
  apply rooted_transport_bound k _ cost _ _ _ hg (measured_scale_col L hL).1 hB
    (fun y x => mul_nonneg hg (hw y x)) hc _ _ hroot y
  · intro z
    rw [← Finset.mul_sum,hrow,mul_one]
  · intro x
    rw [← Finset.mul_sum,hcol,div_eq_mul_inv,one_mul,div_eq_mul_inv]

omit [Fintype Y] in
/-- With one odd measured letter the literal leading open-end
L^-3/2 exactly cancels its measured row factor. -/
theorem measured_one_open (L B : ℝ) (hL : 1≤L)
    (w : Y → X → ℝ) (cost : X → ℝ) (hw : ∀ y x,0≤w y x)
    (hc : ∀ x,cost x≤B) (hrow : ∀ y,∑ x : X,w y x=1) (y : Y) :
    (∑ x : X,(measuredScale L)⁻¹ * originalMeasuredWeight L w y x * cost x)≤B := by
  have hγ : 0<measuredScale L := by unfold measuredScale; positivity
  calc
    _ = ∑ x : X,w y x*cost x := by
      apply Finset.sum_congr rfl
      intro x _
      unfold originalMeasuredWeight
      field_simp
    _ ≤ ∑ x : X,w y x*B := Finset.sum_le_sum
      fun x _ => mul_le_mul_of_nonneg_left (hc x) (hw y x)
    _ = B := by rw [← Finset.sum_mul,hrow,one_mul]

/-- Literal physical row/column powers for any fixed d=k+1≥2.
No volume factor, including coincident roots. -/
theorem measured_d_ge_two (k : ℕ) (hk : 1≤k) (L B : ℝ)
    (hL : 1≤L) (hB : 0≤B) (w : Y → X → ℝ)
    (cost : X → (Fin k → X) → ℝ)
    (hw : ∀ y x, 0≤w y x) (hc : ∀ x xs, 0≤cost x xs)
    (hrow : ∀ y, ∑ x : X,w y x=1)
    (hcol : ∀ x, ∑ y : Y,w y x=1/L^4)
    (hroot : ∀ x, (∑ xs : Fin k → X,cost x xs)≤B) (y : Y) :
    (∑ ys : Fin k → Y,rootedTransport k (originalMeasuredWeight L w) cost y ys)≤B/L := by
  have hLp : 0<L := by linarith
  have hg : 0≤measuredScale L := by unfold measuredScale; positivity
  have hmc := measured_scale_col L hL
  have hr (y : Y) : (∑ x : X,originalMeasuredWeight L w y x)≤measuredScale L := by
    unfold originalMeasuredWeight
    rw [← Finset.mul_sum,hrow,mul_one]
  have hcl (x : X) : (∑ y : Y,originalMeasuredWeight L w y x)≤measuredScale L/L^4 := by
    unfold originalMeasuredWeight
    rw [← Finset.mul_sum,hcol,div_eq_mul_inv,one_mul,div_eq_mul_inv]
  have hpow : (measuredScale L/L^4)^k≤measuredScale L/L^4 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hmc.1 hmc.2) hmc.1
  calc
    _ ≤ measuredScale L*B*(measuredScale L/L^4)^k :=
      rooted_transport_bound k _ cost _ _ _ hg hmc.1 hB
        (fun y x => mul_nonneg hg (hw y x)) hc hr hcl hroot y
    _ ≤ measuredScale L*B*(measuredScale L/L^4) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hg hB)
    _ = _ := by
      rw [show measuredScale L*B*(measuredScale L/L^4) =
        (measuredScale L)^2*B/L^4 by ring, measuredScale_sq L hLp.le]
      field_simp

/-- Exact literal native coarse/fine site roster. This is the physical
input of original Bands/Isometry, rather than an arbitrary ambient
matrix coefficient sum. -/
structure OriginalCenteredWeights (M L : ℕ) where
  w : Site M → Site (M*L) → ℝ
  nonnegative : ∀ y x, 0≤w y x
  row_one : ∀ y, ∑ x : Site (M*L),w y x=1
  column_inverse : ∀ x, ∑ y : Site M,w y x=1/((L:ℝ)^4)

theorem original_joined_free_indices (M L k : ℕ)
    (W : OriginalCenteredWeights M L) (hk : 1≤k) (hL : 2≤L)
    (cost : Site (M*L) → (Fin k → Site (M*L)) → ℝ)
    (B : ℝ) (hB : 0≤B) (hc : ∀ x xs,0≤cost x xs)
    (hroot : ∀ x, (∑ xs : Fin k → Site (M*L),cost x xs)≤B) (y : Site M) :
    (∑ ys : Fin k → Site M,
      rootedTransport k (originalMeasuredWeight (L:ℝ) W.w) cost y ys)≤B/(L:ℝ) :=
  measured_d_ge_two k hk (L:ℝ) B (by exact_mod_cast (show 1≤L by omega)) hB
    W.w cost W.nonnegative hc W.row_one W.column_inverse hroot y

#print axioms Overlap.SeaMass.JoinedFree.sum_other_roots
#print axioms Overlap.SeaMass.JoinedFree.rooted_transport_bound
#print axioms Overlap.SeaMass.JoinedFree.measuredScale_sq
#print axioms Overlap.SeaMass.JoinedFree.measured_exact_root_factor
#print axioms Overlap.SeaMass.JoinedFree.measured_one_open
#print axioms Overlap.SeaMass.JoinedFree.measured_d_ge_two
#print axioms Overlap.SeaMass.JoinedFree.original_joined_free_indices
end Overlap.SeaMass.JoinedFree
