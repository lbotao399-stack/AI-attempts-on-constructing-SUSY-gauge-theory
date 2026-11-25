-- SPDX-License-Identifier: Apache-2.0
import YM.SharpGram.Matrix.Leading

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.Lattice YM.RG YM.Bid YM.Extra.Histories YM.SharpGram
open scoped BigOperators

variable {G : Gauge} {d : ℕ} {F : Labels.Frame G d}

/-- Read the leading map in the first occupied engineering grade. -/
theorem leading_coordinate {T : Heading F} {f c : ℝ} (h : ThresholdDiagonal F T f c)
    (L : Side) (x : F.Coeff) (j : F.Index)
    (below : ∀ i, (F.grades i).1 < (F.grades j).1 → x i = 0) :
    T.leads L x j = (L.val : ℂ) ^ (d - (F.grades j).1) *
      ((c / f : ℝ) : ℂ) ^ (F.grades j).2 * x j := by
  classical
  change T.map (vowel F L x) j = _
  conv_lhs => rw [← Size.sum_axes F (vowel F L x)]
  rw [map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [h.through j j le_rfl, if_pos rfl]
    unfold vowel
    ring
  · intro i _ hij
    by_cases lower : (F.grades i).1 < (F.grades j).1
    · simp [vowel, below i lower]
    · rw [h.through i j (le_of_not_gt lower), if_neg (Ne.symm hij), mul_zero]
  · simp

/-- Exact fine-to-coarse transport in the first occupied grade through any
    finite interval of successive leading maps on the submitted history. -/
theorem leading_interval (H : History G) (x : ℕ → F.Coeff) (e m n : ℕ)
    (steps : ∀ k, m ≤ k → k < m+n → ∃ T : Heading F,
      ThresholdDiagonal F T (H.levels.budget (k+1)).threshold (H.levels.budget k).threshold ∧
      x k = T.leads (H.S.block k) (x (k+1)))
    (below : ∀ j, (F.grades j).1 < e → x (m+n) j = 0) :
    (∀ j, (F.grades j).1 < e → x m j = 0) ∧
    ∀ j, (F.grades j).1 = e → x m j =
      ((H.S.a m / H.S.a (m+n) : ℝ) : ℂ) ^ (d-e) *
      (((H.levels.budget m).threshold / (H.levels.budget (m+n)).threshold : ℝ) : ℂ) ^
        (F.grades j).2 * x (m+n) j := by
  induction n generalizing m with
  | zero =>
    simpa [Nat.add_zero, (H.S.a_pos m).ne', (H.levels.budget m).threshold_pos.ne'] using
      And.intro below (fun (j : F.Index) (_ : (F.grades j).1 = e) => Eq.refl (x m j))
  | succ n ih =>
    have shift : m+(n+1) = (m+1)+n := by omega
    rw [shift] at below ⊢
    obtain ⟨lower,read⟩ := ih (m+1) (fun k hk hk' => steps k (by omega) (by omega)) below
    obtain ⟨T,hT,step⟩ := steps m le_rfl (by omega)
    constructor
    · intro j hj
      rw [step, leading_coordinate hT _ _ j (fun i hi => lower i (hi.trans hj)), lower j hj,
        mul_zero]
    · intro j hj
      rw [step, leading_coordinate hT _ _ j (fun i hi => lower i (hi.trans_eq hj)), read j hj, hj]
      have scale : ((H.S.block m).val : ℝ) * (H.S.a (m+1) / H.S.a ((m+1)+n)) =
          H.S.a m / H.S.a ((m+1)+n) := by
        rw [H.S.a_step m]
        field_simp [(H.S.a_pos ((m+1)+n)).ne', (show ((H.S.block m).val : ℝ) ≠ 0 by positivity)]
      have threshold := div_mul_div_cancel₀ (a := (H.levels.budget m).threshold)
        (c := (H.levels.budget ((m+1)+n)).threshold) (H.levels.budget (m+1)).threshold_pos.ne'
      rw [← threshold, ← scale, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
        mul_pow, mul_pow]
      ring

/-- The actual Wilson factory entry at one step, including the source error. -/
theorem factory_coordinate {C : Family G} {W : Worth} (h : TrueSteps C W)
    (d m N p : ℕ) (hr : C.ref d ≤ m) (hm : m < N) (x : (C.labels.level d).Coeff)
    (j : (C.labels.level d).Index)
    (below : ∀ i, ((C.labels.level d).grades i).1 < ((C.labels.level d).grades j).1 →
      ((C.factory d N p).entries (m+1) x).x i = 0) :
    ‖((C.factory d N p).entries m x).x j -
      ((C.S.block m).val : ℂ) ^ (d-((C.labels.level d).grades j).1) *
      (((C.path.levels.budget m).threshold / (C.path.levels.budget (m+1)).threshold : ℝ) : ℂ) ^
        ((C.labels.level d).grades j).2 * ((C.factory d N p).entries (m+1) x).x j‖ ≤
      barunit (C.S.block m) *
        (C.labels.level d).coeffSize ((C.labels.level d).core (((C.factory d N p).entries (m+1) x).x)) := by
  classical
  obtain ⟨T,diag,_,error⟩ := (h.reads d m N p hr hm).reaches
  rw [← leading_coordinate diag _ _ j below]
  apply le_trans _ (error x)
  exact Finset.single_le_sum (fun i _ => norm_nonneg
    ((((C.factory d N p).entries m x).x -
      T.leads (C.S.block m) (((C.factory d N p).entries (m+1) x).x)) i)) (Finset.mem_univ j)

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.leading_coordinate
#print axioms OctoberRecovery.Sharp.leading_interval
#print axioms OctoberRecovery.Sharp.factory_coordinate
