import YM.Hilbert.Kolmogorov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Step18 receiver of the actual two-stage entrywise approximation in
Schedule Reflection (1), independently of a uniform-in-observing-level
constant. Fixed-period PSD is obtained before, not from, the chessboard
volume bound. All comparisons are of complete signed Gram matrices. -/

open Filter
open scoped Topology BigOperators ComplexOrder Matrix
noncomputable section
namespace Step18Prep
open YM.Analysis

/-- Finite PSD matrices are closed under entrywise limits, using the
pinned donor's actual Gram-kernel closure. -/
theorem finitePSD_limit {I : Type*} [Fintype I]
    (P : ℕ → Matrix I I ℂ) (L : Matrix I I ℂ)
    (hp : ∀ j, (P j).PosSemidef)
    (hl : ∀ i l, Tendsto (fun j => P j i l) atTop (𝓝 (L i l))) :
    L.PosSemidef := by
  have hK : NNKernel (fun i l : I => L i l) :=
    NNKernel.closed (fun j i l => P j i l) (fun j _ f => (hp j).submatrix f) hl
  have h := hK.sampled (id : I → I)
  have e : (Matrix.of (fun i l : I => L (id i) (id l))) = L := by ext i l; rfl
  rw [e] at h
  exact h

/-- Arbitrarily fine entrywise approximations by PSD matrices imply PSD.
This does not select one common approximation for all word families. -/
theorem finitePSD_of_approx {I : Type*} [Fintype I]
    (L : Matrix I I ℂ)
    (h : ∀ ε > 0, ∃ P : Matrix I I ℂ, P.PosSemidef ∧
       ∀ i l, ‖P i l - L i l‖ < ε) :
    L.PosSemidef := by
  classical
  let δ : ℕ → ℝ := fun j => 1 / ((j:ℝ)+1)
  have δpos : ∀ j, 0 < δ j := by intro j; dsimp [δ]; positivity
  choose P hp hclose using fun j => h (δ j) (δpos j)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply finitePSD_limit P L hp
  intro i l
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hδ.eventually (gt_mem_nhds hε)] with j hj
  rw [dist_eq_norm]
  exact (hclose j i l).trans hj

/-- For each fixed comparison/observing level t, the cutoff tail in
Schedule Reflection (1) vanishes. The multiplier may depend arbitrarily
on t and the fixed physical period. -/
theorem fixedTail_vanish (t : ℕ) (A : ℝ) :
    Tendsto (fun j : ℕ => A * (1/2:ℝ)^(j-t)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ))
    (by norm_num) (by norm_num)).comp (tendsto_sub_atTop_nat t)
  simpa only [mul_zero, Function.comp_apply] using h.const_mul A

/-- The actual variable-ratio scale product grows by at least three per
step, so the fixed-observation outer error of Reflection (1) tends to
zero. The multiplier is independent of the intermediate level. -/
theorem growingScaleTail_vanish (M : ℕ → ℝ) (h0 : 1 ≤ M 0)
    (hgrow : ∀ j, 3 * M j ≤ M (j+1)) (C : ℝ) :
    Tendsto (fun t : ℕ => C * (M (t-1))^(-(1/20:ℝ))) atTop (𝓝 0) := by
  have hp : ∀ j : ℕ, (3:ℝ)^j ≤ M j := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      rw [pow_succ,mul_comm]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hgrow j)
  have hm : Tendsto M atTop atTop :=
    tendsto_atTop_mono hp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3))
  have h : Tendsto (fun t : ℕ => (M (t-1))^(-(1/20:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/20)).comp (hm.comp (tendsto_sub_atTop_nat 1))
  simpa only [mul_zero] using h.const_mul C

/-- Exact limit transfer of Schedule Reflection (1), at a fixed selected
period, for a fixed finite family of actual half-words. No all-period
uniform cutoff bounds, no positivity of the original finite matrix,
and no simultaneous t=j estimate are required. -/
theorem fixedPeriodPSD {I : Type*} [Fintype I]
    (K : ℕ → Matrix I I ℂ) (L : Matrix I I ℂ)
    (A E : ℕ → ℝ) (hE : Tendsto E atTop (𝓝 0))
    (hlim : ∀ i l, Tendsto (fun j => K j i l) atTop (𝓝 (L i l)))
    (happrox : ∀ᶠ t in atTop, ∀ᶠ j in atTop,
       ∃ P : Matrix I I ℂ, P.PosSemidef ∧
         ∀ i l, ‖P i l - K j i l‖ ≤ A t * (1/2:ℝ)^(j-t) + E t) :
    L.PosSemidef := by
  classical
  apply finitePSD_of_approx L
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨t,ht,htapprox⟩ := ((hE.eventually (gt_mem_nhds hδ)).and happrox).exists
  have htail : ∀ᶠ j in atTop, A t * (1/2:ℝ)^(j-t) < ε/3 :=
    (fixedTail_vanish t (A t)).eventually (gt_mem_nhds hδ)
  have hentry : ∀ᶠ j in atTop, ∀ i l, ‖K j i l - L i l‖ < ε/3 := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro l
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (hlim i l) (ε/3) hδ)
  obtain ⟨j,hj,hj',P,hP,hbound⟩ := (htail.and (hentry.and htapprox)).exists
  refine ⟨P,hP,fun i l => ?_⟩
  have hs : P i l-L i l = (P i l-K j i l)+(K j i l-L i l) := by ring
  rw [hs]
  refine (norm_add_le _ _).trans_lt ?_
  linarith [hbound i l,hj' i l]

/-- On a common canonical family of half-words, one may apply the
actual finite sampled comparison separately for every fixed physical
period and every finite family. Only AFTER obtaining those PSD kernels
take the common volume limit. The parameter d indexes selected periods. -/
theorem canonicalFixedThenVolume {X : Type*}
    (K : ℕ → ℕ → X → X → ℂ) (per : ℕ → X → X → ℂ)
    (L : X → X → ℂ)
    (hcut : ∀ d x y, Tendsto (fun j => K d j x y) atTop (𝓝 (per d x y)))
    (hvol : ∀ x y, Tendsto (fun d => per d x y) atTop (𝓝 (L x y)))
    (hcompare : ∀ d m (w : Fin m → X),
      ∃ A E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
       ∀ᶠ t in atTop, ∀ᶠ j in atTop,
         ∃ P : Matrix (Fin m) (Fin m) ℂ, P.PosSemidef ∧
           ∀ i l, ‖P i l - K d j (w i) (w l)‖ ≤
                     A t * (1/2:ℝ)^(j-t) + E t) :
    (∀ d, NNKernel (per d)) ∧ NNKernel L := by
  have hper : ∀ d, NNKernel (per d) := by
    intro d m w
    obtain ⟨A,E,hE,hcmp⟩ := hcompare d m w
    exact fixedPeriodPSD (fun j => Matrix.of (fun i l => K d j (w i) (w l)))
      (Matrix.of (fun i l => per d (w i) (w l))) A E hE
      (fun i l => hcut d (w i) (w l)) hcmp
  exact ⟨hper, NNKernel.closed per hper hvol⟩

/-- Schedule Reflection (1) itself: only sufficiently large fixed t
is required, with variable-ratio comparison scales and no uniform A. -/
theorem canonicalScheduleFixedThenVolume {X : Type*}
    (K : ℕ → ℕ → X → X → ℂ) (per : ℕ → X → X → ℂ)
    (L : X → X → ℂ)
    (hcut : ∀ d x y, Tendsto (fun j => K d j x y) atTop (𝓝 (per d x y)))
    (hvol : ∀ x y, Tendsto (fun d => per d x y) atTop (𝓝 (L x y)))
    (hcompare : ∀ d m (w : Fin m → X),
      ∃ (A M : ℕ → ℝ) (C : ℝ), 1 ≤ M 0 ∧
       (∀ j, 3 * M j ≤ M (j+1)) ∧
       ∀ᶠ t in atTop, ∀ᶠ j in atTop,
         ∃ P : Matrix (Fin m) (Fin m) ℂ, P.PosSemidef ∧
           ∀ i l, ‖P i l - K d j (w i) (w l)‖ ≤
                     A t * (1/2:ℝ)^(j-t) + C * (M (t-1))^(-(1/20:ℝ))) :
    (∀ d, NNKernel (per d)) ∧ NNKernel L := by
  apply canonicalFixedThenVolume K per L hcut hvol
  intro d m w
  obtain ⟨A,M,C,h0,hgrow,hcmp⟩ := hcompare d m w
  exact ⟨A,_,growingScaleTail_vanish M h0 hgrow C,hcmp⟩

/-- Local finite families fit inside the torus half only for sufficiently
large volume. This avoids asserting positivity for non-fitting families
at every selected period. First cutoff at fixed d, then volume d→∞. -/
theorem canonicalEventuallyVolume {X : Type*}
    (K : ℕ → ℕ → X → X → ℂ) (per : ℕ → X → X → ℂ)
    (L : X → X → ℂ)
    (hcut : ∀ d x y, Tendsto (fun j => K d j x y) atTop (𝓝 (per d x y)))
    (hvol : ∀ x y, Tendsto (fun d => per d x y) atTop (𝓝 (L x y)))
    (hcompare : ∀ m (w : Fin m → X), ∀ᶠ d in atTop,
      ∃ (A M : ℕ → ℝ) (C : ℝ), 1 ≤ M 0 ∧
       (∀ j, 3 * M j ≤ M (j+1)) ∧
       ∀ᶠ t in atTop, ∀ᶠ j in atTop,
         ∃ P : Matrix (Fin m) (Fin m) ℂ, P.PosSemidef ∧
           ∀ i l, ‖P i l - K d j (w i) (w l)‖ ≤
                     A t * (1/2:ℝ)^(j-t) + C * (M (t-1))^(-(1/20:ℝ))) :
    NNKernel L := by
  intro m w
  apply finitePSD_of_approx
  intro ε hε
  have hnear : ∀ᶠ d in atTop, ∀ i l, ‖per d (w i) (w l)-L (w i) (w l)‖ < ε := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro l
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (hvol (w i) (w l)) ε hε)
  obtain ⟨d, hclose, A, M, C, h0, hgrow, hcmp⟩ :=
    (hnear.and (hcompare m w)).exists
  refine ⟨Matrix.of (fun i l => per d (w i) (w l)), ?_, hclose⟩
  exact fixedPeriodPSD (fun j => Matrix.of (fun i l => K d j (w i) (w l)))
      (Matrix.of (fun i l => per d (w i) (w l))) A _
      (growingScaleTail_vanish M h0 hgrow C)
      (fun i l => hcut d (w i) (w l)) hcmp

/-- Density extension for PSD, once one supplies genuine simultaneous
kernel convergence of compactly supported approximants to arbitrary
halfwords. No topology on the word index set needs to be invented. -/
theorem PSD_of_word_approx {X Y : Type*} (K : X → X → ℂ)
    (L : Y → Y → ℂ) (h : NNKernel K) (approx : ℕ → Y → X)
    (hlim : ∀ x y, Tendsto (fun n => K (approx n x) (approx n y)) atTop (𝓝 (L x y))) :
    NNKernel L :=
  NNKernel.closed (fun n x y => K (approx n x) (approx n y))
    (fun n => h.titled (approx n)) hlim

#print axioms canonicalEventuallyVolume
#print axioms PSD_of_word_approx
#print axioms canonicalScheduleFixedThenVolume
#print axioms finitePSD_limit
#print axioms finitePSD_of_approx
#print axioms fixedTail_vanish
#print axioms growingScaleTail_vanish
#print axioms fixedPeriodPSD
#print axioms canonicalFixedThenVolume
end Step18Prep
