import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Sum

/-! Step16 fixed-list Fourier and spatial partition weight.
The radius is max of coordinate magnitudes; no hypotheses on the physical
functional or regulator enter the summability result. -/
open scoped BigOperators SchwartzMap
open Finset Filter
open scoped Topology
noncomputable section
namespace Step16Joint

/-- Sup-norm radius on the integer translation / frequency lattice. -/
def radius {d : ℕ} (z : Fin d → ℤ) : ℕ :=
  Finset.univ.sup (fun i => (z i).natAbs)

/-- Integer box with (2r+1)^d elements, also for d=0. -/
def box (d r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(r : ℤ)) (r : ℤ))

theorem radius_mem_box {d : ℕ} {z : Fin d → ℤ} {r : ℕ} (h : radius z ≤ r) :
    z ∈ box d r := by
  rw [box, Fintype.mem_piFinset]
  intro i
  have hi : (z i).natAbs ≤ r := le_trans (Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)) h
  have hj : |z i| ≤ (r : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  exact Finset.mem_Icc.mpr (abs_le.mp hj)

theorem card_box (d r : ℕ) : (box d r).card = (2*r+1)^d := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

def weight (d : ℕ) (z : Fin d → ℤ) : ℝ :=
  1 / ((radius z : ℝ) + 1)^(d+2)

theorem weight_nonneg (d : ℕ) (z : Fin d → ℤ) : 0 ≤ weight d z := by
  unfold weight
  positivity

private theorem sum_inverse_square_le_two (N : ℕ) :
    ∑ r ∈ Finset.range N, 1 / ((r : ℝ) + 1)^2 ≤ 2 := by
  calc
    _ ≤ ∑ r ∈ Finset.range N, 2 * (1 / ((r : ℝ) + 1) - 1 / (((r+1 : ℕ) : ℝ) + 1)) := by
      apply Finset.sum_le_sum
      intro r _
      push_cast
      have h1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (r : ℝ) + 1 + 1 := by positivity
      field_simp
      nlinarith
    _ = 2 * (1 - 1 / ((N : ℝ)+1)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      norm_num
    _ ≤ 2 := by
      have h : 0 ≤ 1 / ((N : ℝ)+1) := by positivity
      linarith

/-- A direct box-count bound; using the whole box as a shell majorant
already yields the d+2 summable exponent in Limits §§4–5. -/
theorem sum_weight_le (d : ℕ) (s : Finset (Fin d → ℤ)) :
    ∑ z ∈ s, weight d z ≤ 2 * (2 : ℝ)^d := by
  classical
  let N := s.sup radius + 1
  have hmaps : ∀ z ∈ s, radius z ∈ Finset.range N := by
    intro z hz
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hz))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ r ∈ Finset.range N, ((2 : ℝ)^d) * (1 / ((r : ℝ)+1)^2) := by
      apply Finset.sum_le_sum
      intro r _
      let t := s.filter fun z => radius z = r
      have ht : t ⊆ box d r := by
        intro z hz
        exact radius_mem_box (Finset.mem_filter.mp hz).2.le
      have hc : (t.card : ℝ) ≤ ((2 : ℝ)*(r+1))^d := by
        have hcc := (Finset.card_le_card ht).trans_eq (card_box d r)
        have hcr : (t.card : ℝ) ≤ (2*(r:ℝ)+1)^d := by exact_mod_cast hcc
        exact hcr.trans (pow_le_pow_left₀ (by positivity) (by linarith [show (0:ℝ) ≤ (r:ℝ) by positivity]) _)
      change ∑ z ∈ t, weight d z ≤ _
      calc
        _ = (t.card : ℝ) * (1 / ((r:ℝ)+1)^(d+2)) := by
          have he : ∀ z ∈ t, weight d z = 1/((r:ℝ)+1)^(d+2) := by
            intro z hz
            simp only [weight, (Finset.mem_filter.mp hz).2]
          rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ)*(r+1))^d * (1 / ((r:ℝ)+1)^(d+2)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by
          rw [mul_pow, pow_add]
          have hp : ((r:ℝ)+1)^d ≠ 0 := by positivity
          field_simp
    _ = (2 : ℝ)^d * (∑ r ∈ Finset.range N, 1 / ((r:ℝ)+1)^2) := by rw [Finset.mul_sum]
    _ ≤ 2 * (2 : ℝ)^d := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (sum_inverse_square_le_two N) (by positivity)

/-- Applies to joint n-point Fourier frequencies and integer translations
by d=4*n exactly, with no estimate uniform in n required. -/
theorem summable_weight (d : ℕ) : Summable (weight d) :=
  summable_of_sum_le (weight_nonneg d) (sum_weight_le d)

theorem tsum_weight_le (d : ℕ) : ∑' z, weight d z ≤ 2 * (2 : ℝ)^d :=
  Real.tsum_le_of_sum_le (weight_nonneg d) (sum_weight_le d)

#print axioms radius_mem_box
#print axioms card_box
#print axioms sum_weight_le
#print axioms summable_weight
#print axioms tsum_weight_le


/-- Interchange a pointwise convergent countable test decomposition with the
finite signed lattice sum. There is no positivity assumption on w. The
same w must include the physical source insertions and the same denominator
for every term; this does not produce a physical estimate by itself. -/
theorem finiteEval_tsum {I X J : Type*} [Fintype I]
    (p : I → X) (w : I → ℂ) (g : J → X → ℂ) (f : X → ℂ)
    (h : ∀ i, HasSum (fun n => g n (p i)) (f (p i))) :
    ∑' n, ∑ i, w i * g n (p i) = ∑ i, w i * f (p i) := by
  classical
  rw [Summable.tsum_finsetSum (s := Finset.univ)
    (fun i _ => ((h i).mul_left (w i)).summable)]
  exact Finset.sum_congr rfl (fun i _ => ((h i).mul_left (w i)).tsum_eq)

/-- Quantitative form of the Fourier coefficient times product-profile
growth cancellation. Written r=m+d+2 and d=4*k. -/
theorem fourierTerm_bound (d m : ℕ) (n : Fin d → ℤ)
    {c a : ℂ} {A B : ℝ} (hA : 0 ≤ A)
    (hc : ‖c‖ ≤ A / ((radius n : ℝ)+1)^(m+d+2))
    (ha : ‖a‖ ≤ B * ((radius n : ℝ)+1)^m) :
    ‖c*a‖ ≤ A*B*weight d n := by
  rw [norm_mul]
  calc
    _ ≤ (A / ((radius n : ℝ)+1)^(m+d+2)) *
        (B * ((radius n : ℝ)+1)^m) :=
      mul_le_mul hc ha (norm_nonneg _) (by positivity)
    _ = _ := by
      unfold weight
      rw [show m+d+2 = m+(d+2) by omega, pow_add]
      have hp : ((radius n : ℝ)+1)^m ≠ 0 := by positivity
      field_simp

/-- Local Fourier lift through the exact finite site sum. Joint Fourier
coefficient convergence on the finitely many actual site tuples suffices
for the interchange (no artificial factorization of the site weights).
Given the original local product bound and coefficient estimate, the
joint compact-test bound follows with the explicit universal lattice sum. -/
theorem finiteEval_fourier_bound {I X : Type*} [Fintype I]
    (p : I → X) (w : I → ℂ) (d m : ℕ)
    (c : (Fin d → ℤ) → ℂ) (profiles : (Fin d → ℤ) → X → ℂ) (f : X → ℂ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ n, ‖c n‖ ≤ A / ((radius n : ℝ)+1)^(m+d+2))
    (hprofile : ∀ n, ‖∑ i, w i * profiles n (p i)‖ ≤ B * ((radius n : ℝ)+1)^m)
    (h : ∀ i, HasSum (fun n => c n * profiles n (p i)) (f (p i))) :
    ‖∑ i, w i * f (p i)‖ ≤ A * B * (2 * (2 : ℝ)^d) := by
  classical
  let F := fun n => c n * ∑ i, w i * profiles n (p i)
  have hb : ∀ n, ‖F n‖ ≤ A * B * weight d n := fun n =>
    fourierTerm_bound d m n hA (hc n) (hprofile n)
  have hs : Summable (fun n => A * B * weight d n) :=
    (summable_weight d).mul_left (A * B)
  have hn : Summable (fun n => ‖F n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  have hex : ∑' n, F n = ∑ i, w i * f (p i) := by
    have he := finiteEval_tsum p w (fun n x => c n * profiles n x) f h
    simpa [F, Finset.mul_sum, mul_left_comm] using he
  rw [← hex]
  calc
    _ ≤ ∑' n, ‖F n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, A * B * weight d n := Summable.tsum_le_tsum hb hn hs
    _ = A * B * ∑' n, weight d n := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (tsum_weight_le d) (mul_nonneg hA hB)

/-- Partition globalization of uniform local joint estimates. The
individual terms g n may be actual product-bump localization of the joint
test, with full physical contact prescription kept inside the finite sum.
No limiting interchange is assumed; we first sum at fixed regulator. -/
theorem finiteEval_partition_bound {I X : Type*} [Fintype I]
    (p : I → X) (w : I → ℂ) (d : ℕ)
    (g : (Fin d → ℤ) → X → ℂ) (f : X → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n, ‖∑ i, w i * g n (p i)‖ ≤ C * weight d n)
    (h : ∀ i, HasSum (fun n => g n (p i)) (f (p i))) :
    ‖∑ i, w i * f (p i)‖ ≤ C * (2 * (2 : ℝ)^d) := by
  classical
  let F := fun n => ∑ i, w i * g n (p i)
  have hs : Summable (fun n => C * weight d n) :=
    (summable_weight d).mul_left C
  have hn : Summable (fun n => ‖F n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg hs
  have he : ∑' n, F n = ∑ i, w i * f (p i) := finiteEval_tsum p w g f h
  rw [← he]
  calc
    _ ≤ ∑' n, ‖F n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, C * weight d n := Summable.tsum_le_tsum hg hn hs
    _ = C * ∑' n, weight d n := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (tsum_weight_le d) hC

#print axioms finiteEval_tsum
#print axioms fourierTerm_bound
#print axioms finiteEval_fourier_bound
#print axioms finiteEval_partition_bound


/-- The exact real test domain used by Paper.latticeCorrelation. The
flattening agrees with 4*k coordinates, without changing the test norm. -/
abbrev JointSpace (k : ℕ) := Fin k → EuclideanSpace ℝ (Fin 4)

def translationCenter (k : ℕ) (n : Fin (4*k) → ℤ) : JointSpace k :=
  fun j => WithLp.toLp 2 (fun μ => (n (finProdFinEquiv (μ,j)) : ℝ))

theorem radius_le_center (k : ℕ) (n : Fin (4*k) → ℤ) :
    (radius n : ℝ) ≤ ‖translationCenter k n‖ := by
  classical
  by_cases hn : (Finset.univ : Finset (Fin (4*k))).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hn (fun i => (n i).natAbs)
    change (↑(Finset.univ.sup (fun i => (n i).natAbs)) : ℝ) ≤ _
    rw [hi]
    obtain ⟨⟨μ,j⟩, rfl⟩ := finProdFinEquiv.surjective i
    have h1 : ‖(n (finProdFinEquiv (μ,j)) : ℝ)‖ ≤ ‖translationCenter k n j‖ :=
      PiLp.norm_apply_le (translationCenter k n j) μ
    have h2 := norm_le_pi_norm (translationCenter k n) j
    simpa only [Real.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] using h1.trans h2
  · simp only [Finset.not_nonempty_iff_eq_empty] at hn
    simp [radius, hn]

theorem radius_le_norm_add_margin (k : ℕ) (n : Fin (4*k) → ℤ)
    (x : JointSpace k) (R : ℝ) (hnear : ‖x-translationCenter k n‖ ≤ R) :
    (radius n : ℝ) ≤ ‖x‖ + R := by
  have h1 := radius_le_center k n
  have h2 : ‖translationCenter k n‖ ≤ ‖x‖ + ‖x-translationCenter k n‖ := by
    have h := norm_sub_le x (x-translationCenter k n)
    simpa using h
  linarith

/-- A finite controlling Schwartz seminorm is the max over an explicit
rectangle of the canonical seminorms. -/
def seminormRect {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s r : ℕ) (f : 𝓢(X,ℂ)) : ℝ :=
  ((Finset.Iic (s,r)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)) f

/-- Derivative weight estimate on a translated box. The polynomial loss
from comparing the box center to the evaluation point has a constant
independent of that center. -/
theorem localized_derivative_bound (k : ℕ) (n : Fin (4*k) → ℤ)
    (f : 𝓢(JointSpace k,ℂ)) (r j : ℕ) (hj : j ≤ r)
    (x : JointSpace k) (R : ℝ) (hR : 0 ≤ R)
    (hnear : ‖x-translationCenter k n‖ ≤ R) :
    ‖iteratedFDeriv ℝ j f x‖ ≤
      (1+R)^(4*k+2) * 2^(4*k+2) * seminormRect (4*k+2) r f * weight (4*k) n := by
  let s := 4*k+2
  have hrad := radius_le_norm_add_margin k n x R hnear
  have hbase : (radius n : ℝ)+1 ≤ (1+R)*(1+‖x‖) := by
    nlinarith [mul_nonneg hR (norm_nonneg x)]
  have hpow := pow_le_pow_left₀ (show (0:ℝ) ≤ (radius n : ℝ)+1 by positivity) hbase s
  rw [mul_pow] at hpow
  have hsem : (1+‖x‖)^s * ‖iteratedFDeriv ℝ j f x‖ ≤
      2^s * seminormRect s r f := by
    simpa [seminormRect] using (SchwartzMap.one_add_le_sup_seminorm_apply
      (m := (s,r)) (k := s) (n := j) (by simp) hj f x (𝕜 := ℂ))
  have hadd : ((radius n : ℝ)+1)^s * ‖iteratedFDeriv ℝ j f x‖ ≤
      (1+R)^s * (2^s * seminormRect s r f) := by
    calc
      _ ≤ ((1+R)^s * (1+‖x‖)^s) * ‖iteratedFDeriv ℝ j f x‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = _ * ((1+‖x‖)^s * ‖iteratedFDeriv ℝ j f x‖) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsem (by positivity)
  have hp : 0 < ((radius n : ℝ)+1)^s := by positivity
  have hh : ‖iteratedFDeriv ℝ j f x‖ ≤ (1+R)^s * (2^s * seminormRect s r f) / ((radius n : ℝ)+1)^s := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm ‖iteratedFDeriv ℝ j f x‖]
    exact hadd
  change ‖iteratedFDeriv ℝ j f x‖ ≤ (1+R)^s * 2^s * seminormRect s r f * (1 / ((radius n : ℝ)+1)^s)
  rw [show (1+R)^s * 2^s * seminormRect s r f * (1 / ((radius n : ℝ)+1)^s) =
      (1+R)^s * (2^s * seminormRect s r f) / ((radius n : ℝ)+1)^s by ring]
  exact hh

#print axioms radius_le_center
#print axioms radius_le_norm_add_margin
#print axioms localized_derivative_bound


/-- Uniform Leibniz loss for a product bump at an integer-translation cell.
The derivative support condition is explicit; it is satisfied by a compact
smooth bump localized to the closed R-neighborhood of the cell center.
The derivative bounds B for a translated fixed bump are to be supplied by
translation invariance. This no longer assumes the product-localized test
itself has the desired spatial decay. -/
theorem localized_mul_derivative_bound (k : ℕ) (n : Fin (4*k) → ℤ)
    (f : 𝓢(JointSpace k,ℂ)) (χ : JointSpace k → ℂ)
    (r j : ℕ) (hj : j ≤ r) (hχ : ContDiff ℝ r χ) (x : JointSpace k) (R B : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hjet : ∀ i ≤ r, ‖iteratedFDeriv ℝ i χ x‖ ≤ B)
    (hsupp : ∀ i ≤ r, ‖iteratedFDeriv ℝ i χ x‖ ≠ 0 →
      ‖x-translationCenter k n‖ ≤ R) :
    ‖iteratedFDeriv ℝ j (fun y => χ y * f y) x‖ ≤
      2^r * B * ((1+R)^(4*k+2) * 2^(4*k+2) *
         seminormRect (4*k+2) r f * weight (4*k) n) := by
  let L := (1+R)^(4*k+2) * 2^(4*k+2) * seminormRect (4*k+2) r f * weight (4*k) n
  have hL : 0 ≤ L := by
    unfold L seminormRect weight
    positivity
  have hmul := norm_iteratedFDeriv_mul_le hχ (f.smooth r) x (n := j) (by exact_mod_cast hj)
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (j-i) f x‖ := hmul
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * (B * L) := by
      apply Finset.sum_le_sum
      intro i hi
      have hir : i ≤ r := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hz : ‖iteratedFDeriv ℝ i χ x‖ = 0
      · rw [hz, zero_mul]
        exact mul_nonneg hB hL
      · have hdf : ‖iteratedFDeriv ℝ (j-i) f x‖ ≤ L :=
          localized_derivative_bound k n f r (j-i) (le_trans (Nat.sub_le _ _) hj)
            x R hR (hsupp i hir hz)
        exact mul_le_mul (hjet i hir) hdf (norm_nonneg _) hB
    _ = 2^j * (B * L) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num
    _ ≤ _ := by
      calc
        _ ≤ (2:ℝ)^r * (B*L) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hB hL)
        _ = _ := by unfold L; ring

#print axioms localized_mul_derivative_bound


/-- Conditional global Schwartz bound at the actual finite-regulator
evaluation stage. All original complex site coefficients are unchanged.
The hypotheses hlocal and hpartition are exactly where the fixed-box
physical estimate and a smooth product partition of unity enter.
Uniformity in k is neither needed nor claimed. -/
theorem finiteEval_schwartz_partition_bound {I : Type*} [Fintype I]
    (k r : ℕ) (p : I → JointSpace k) (w : I → ℂ)
    (f : 𝓢(JointSpace k,ℂ))
    (χ : (Fin (4*k) → ℤ) → JointSpace k → ℂ)
    (R B C : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hχ : ∀ n, ContDiff ℝ r (χ n))
    (hjet : ∀ n i, i ≤ r → ∀ x, ‖iteratedFDeriv ℝ i (χ n) x‖ ≤ B)
    (hsupp : ∀ n i, i ≤ r → ∀ x,
        ‖iteratedFDeriv ℝ i (χ n) x‖ ≠ 0 → ‖x - translationCenter k n‖ ≤ R)
    (hpartition : ∀ i, HasSum (fun n => χ n (p i)) 1)
    (hlocal : ∀ n (M : ℝ), 0 ≤ M →
      (∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j (fun y => χ n y * f y) x‖ ≤ M) →
      ‖∑ i, w i * (χ n (p i) * f (p i))‖ ≤ C*M) :
    ‖∑ i, w i * f (p i)‖ ≤
      (C * (2^r * B * ((1+R)^(4*k+2) * 2^(4*k+2) * seminormRect (4*k+2) r f))) *
        (2 * (2 : ℝ)^(4*k)) := by
  let K := 2^r * B * ((1+R)^(4*k+2) * 2^(4*k+2) * seminormRect (4*k+2) r f)
  have hK : 0 ≤ K := by unfold K seminormRect; positivity
  have hbb : ∀ n, ‖∑ i, w i * (χ n (p i) * f (p i))‖ ≤ C*K*weight (4*k) n := by
    intro n
    have hj : ∀ j ≤ r, ∀ x,
        ‖iteratedFDeriv ℝ j (fun y => χ n y * f y) x‖ ≤ K*weight (4*k) n := by
      intro j h x
      have hmul := localized_mul_derivative_bound k n f (χ n) r j h (hχ n) x R B hR hB
        (fun i hi => hjet n i hi x) (fun i hi => hsupp n i hi x)
      simpa only [K, mul_assoc] using hmul
    have he := hlocal n (K*weight (4*k) n) (mul_nonneg hK (weight_nonneg _ _)) hj
    rwa [← mul_assoc] at he
  have hp : ∀ i, HasSum (fun n => χ n (p i) * f (p i)) (f (p i)) := by
    intro i
    simpa only [one_mul] using (hpartition i).mul_right (f (p i))
  exact finiteEval_partition_bound p w (4*k) (fun n y => χ n y * f y) f
    (mul_nonneg hC hK) hbb hp

#print axioms finiteEval_schwartz_partition_bound


/-- Summability of the localized compact-limit functionals. These are
linear maps on the *original* Schwartz test, obtained by multiplication
with the fixed partition bump followed by the already constructed compact
test limit. The bound is uniform over translates, after both selected
limits, not assumed at each finite period. -/
theorem localLimit_norm_summable (k r : ℕ)
    (A : (Fin (4*k) → ℤ) → (𝓢(JointSpace k,ℂ) →ₗ[ℂ] ℂ))
    (C : ℝ)
    (hbound : ∀ n f, ‖A n f‖ ≤ C * seminormRect (4*k+2) r f * weight (4*k) n)
    (f : 𝓢(JointSpace k,ℂ)) :
    Summable (fun n => ‖A n f‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbound n f)
    ((summable_weight _).mul_left (C * seminormRect _ _ f))

/-- Build the global Schwartz CLM directly from the compact-limit
partition pieces. This is the post-limit extension in Limits §5:
locally uniform bounds suffice and no uncontrolled limit over all cells
at finite volume is taken. -/
def postLimit_schwartz (k r : ℕ)
    (A : (Fin (4*k) → ℤ) → (𝓢(JointSpace k,ℂ) →ₗ[ℂ] ℂ))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n f, ‖A n f‖ ≤ C * seminormRect (4*k+2) r f * weight (4*k) n) :
    𝓢(JointSpace k,ℂ) →L[ℂ] ℂ := by
  have hs (f) : Summable (fun n => A n f) :=
    summable_norm_iff.mp (localLimit_norm_summable k r A C hbound f)
  refine SchwartzMap.mkCLMtoNormedSpace (fun f => ∑' n, A n f) ?_ ?_
    ⟨Finset.Iic (4*k+2,r), C * (2 * (2 : ℝ)^(4*k)), by positivity, ?_⟩
  · intro f g
    simpa only [map_add] using (hs f).tsum_add (hs g)
  · intro a f
    simp only [LinearMap.map_smul, RingHom.id_apply, smul_eq_mul, tsum_mul_left]
  · intro f
    have hn := localLimit_norm_summable k r A C hbound f
    have hp : 0 ≤ seminormRect (4*k+2) r f := by unfold seminormRect; positivity
    change ‖∑' n, A n f‖ ≤ C * (2 * (2 : ℝ)^(4*k)) * seminormRect (4*k+2) r f
    calc
      _ ≤ ∑' n, ‖A n f‖ := norm_tsum_le_tsum_norm hn
      _ ≤ ∑' n, C * seminormRect (4*k+2) r f * weight (4*k) n :=
        Summable.tsum_le_tsum (fun n => hbound n f) hn
          ((summable_weight _).mul_left (C*seminormRect _ _ f))
      _ = C * seminormRect (4*k+2) r f * ∑' n, weight (4*k) n := tsum_mul_left
      _ ≤ (C*seminormRect (4*k+2) r f)*(2*(2:ℝ)^(4*k)) :=
        mul_le_mul_of_nonneg_left (tsum_weight_le _) (mul_nonneg hC hp)
      _ = _ := by ring

/-- The constructed global distribution agrees with the actual common
selected compact-test limit. For a given compact test, the partition has
a finite active cell set s. It suffices to have the finite decomposition
on this set eventually along the filter (e.g. once the boxes fit in the
selected physical period). The limit on each retained piece is then
taken before the finite sum, with no illicit uniformity in the period. -/
theorem postLimit_compact_agrees {J : Type*} (l : Filter J)
    (k r : ℕ)
    (A : (Fin (4*k) → ℤ) → (𝓢(JointSpace k,ℂ) →ₗ[ℂ] ℂ))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n f, ‖A n f‖ ≤ C * seminormRect (4*k+2) r f * weight (4*k) n)
    (f : 𝓢(JointSpace k,ℂ)) (s : Finset (Fin (4*k) → ℤ))
    (hzero : ∀ n ∉ s, A n f = 0)
    (piece : (Fin (4*k) → ℤ) → J → ℂ) (whole : J → ℂ)
    (hpart : (fun j => ∑ n ∈ s, piece n j) =ᶠ[l] whole)
    (hlim : ∀ n ∈ s, Tendsto (piece n) l (𝓝 (A n f))) :
    Tendsto whole l (𝓝 (postLimit_schwartz k r A C hC hbound f)) := by
  change Tendsto whole l (𝓝 (∑' n, A n f))
  rw [tsum_eq_sum hzero]
  exact (tendsto_finsetSum s hlim).congr' hpart

/-- Derive the local-limit weighted estimate from the actual local jet
bound and the already-proved translated bump Leibniz estimate. The
physical compact-limit functional is not replaced by another law. -/
theorem localLimit_bound_from_jets (k r : ℕ)
    (A : (Fin (4*k) → ℤ) → (𝓢(JointSpace k,ℂ) →ₗ[ℂ] ℂ))
    (χ : (Fin (4*k) → ℤ) → JointSpace k → ℂ)
    (R B C : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hχ : ∀ n, ContDiff ℝ r (χ n))
    (hjet : ∀ n i, i ≤ r → ∀ x, ‖iteratedFDeriv ℝ i (χ n) x‖ ≤ B)
    (hsupp : ∀ n i, i ≤ r → ∀ x,
        ‖iteratedFDeriv ℝ i (χ n) x‖ ≠ 0 → ‖x - translationCenter k n‖ ≤ R)
    (hlocal : ∀ n (f : 𝓢(JointSpace k,ℂ)) (M : ℝ), 0 ≤ M →
      (∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j (fun y => χ n y * f y) x‖ ≤ M) →
      ‖A n f‖ ≤ C*M) :
    ∀ n f, ‖A n f‖ ≤
      (C * (2^r * B * ((1+R)^(4*k+2) * 2^(4*k+2)))) *
        seminormRect (4*k+2) r f * weight (4*k) n := by
  intro n f
  let M := 2^r * B * ((1+R)^(4*k+2) * 2^(4*k+2) *
         seminormRect (4*k+2) r f * weight (4*k) n)
  have hM : 0 ≤ M := by unfold M seminormRect weight; positivity
  have hj : ∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j (fun y => χ n y * f y) x‖ ≤ M := by
    intro j hj x
    exact localized_mul_derivative_bound k n f (χ n) r j hj (hχ n) x R B hR hB
      (fun i hi => hjet n i hi x) (fun i hi => hsupp n i hi x)
  calc
    _ ≤ C*M := hlocal n f M hM hj
    _ = _ := by unfold M; ring

#print axioms localLimit_norm_summable
#print axioms postLimit_schwartz
#print axioms postLimit_compact_agrees
#print axioms localLimit_bound_from_jets
end Step16Joint
