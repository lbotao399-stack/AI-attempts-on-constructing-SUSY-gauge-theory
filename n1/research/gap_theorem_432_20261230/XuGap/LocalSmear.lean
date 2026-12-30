import XuGap.EnergyBlocks
import XuGap.EnergyGrowth
import XuGap.TimeShell
import XuGap.TimeTail

/-!
# Replacing all kernels by compact smears before exchanging fields

Both the full map and its replacement act on the same smooth domain.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : EnergyPieces D H}

section

variable {P : Type*} {E : P → EnergyPieces D H}

structure WindowCost (E : P → EnergyPieces D H) (A F : P → ℝ → Module.End ℂ D) : Prop where
  full : PolynomialCost E A
  error : RapidCost E (A-F)

variable {A B F G : P → ℝ → Module.End ℂ D} {m : ℕ} {C : ℝ}

theorem WindowCost.localBound (a : WindowCost E A F) : PolynomialCost E F := by
  have h := a.full.sub a.error.polynomial
  rwa [sub_sub_cancel] at h

theorem WindowCost.one (E : P → EnergyPieces D H) : WindowCost E 1 1 :=
  ⟨polynomial_one E, by rw [sub_self]; exact rapid_zero E⟩

theorem WindowCost.mul (a : WindowCost E A F) (b : WindowCost E B G) :
    WindowCost E (A*B) (F*G) :=
  ⟨a.full.mul b.full, rapid_product_error a.full b.localBound a.error b.error⟩

end

variable {m : ℕ} {C : ℝ}

def TimeField.scaled (T : TimeField E m C) (f : TimeTest) (K : ℝ) : Module.End ℂ D :=
  T.smear (timeDilate f K)

def TimeField.localScale (T : TimeField E m C) (b : ContDiffBump (0 : ℝ))
    (f : TimeTest) (K : ℝ) : Module.End ℂ D :=
  T.smear (timeLocal b (timeDilate f K))

section

variable [CompleteSpace H] {P : Type*} {F : P → EnergyPieces D H}
  (T : ∀ w, TimeField (F w) m C) (hc : 0 ≤ C)

include hc in
theorem TimeField.scaled_growth (f : TimeTest) : PolynomialCost F (fun w => (T w).scaled f) := by
  intro r
  have hu := unitCost_nonneg r m hc
  refine ⟨r+m+2,r+m+2+1,unitCost r m C * timeCost f (r+m+2),
    mul_nonneg hu (timeCost_nonneg _ _),?_⟩
  intro w K hk u
  refine ((T w).energy r _ u).trans ?_
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (timeDilate_cost f hk (r+m+2)) hu).trans_eq ?_) (apply_nonneg _ _)
  ring

include hc in
theorem TimeField.window (b : ContDiffBump (0 : ℝ)) (f : TimeTest) :
    WindowCost F (fun w => (T w).scaled f) (fun w => (T w).localScale b f) := by
  refine ⟨TimeField.scaled_growth T hc f,?_⟩
  intro r
  have hu := unitCost_nonneg r m hc
  refine ⟨r+m+2,fun d => ⟨unitCost r m C * tailCost b f (r+m+2) d,
      mul_nonneg hu (tailCost_nonneg _ _ _ _),?_⟩⟩
  intro w K hk u
  have hp : 0 < K := zero_lt_one.trans_le hk
  rw [Pi.sub_apply, Pi.sub_apply,TimeField.scaled,TimeField.localScale,← map_sub]
  refine (mul_le_mul_of_nonneg_left ((T w).energy r (timeTail b f K) u)
    (pow_nonneg hp.le d)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (timeTail_cost b f hk (r+m+2) d) hu)
    (apply_nonneg ((F w).p (r+m+2)) u))
  ring

end

variable (T : TimeField E m C)

theorem TimeField.scaled_twice (K : ℝ) :
    T.scaled (timeDilate timeLow 2) K = T.scaled timeLow (2*K) := by
  unfold TimeField.scaled
  congr 1
  by_cases h : K = 0
  · subst K
    simp [timeDilate]
  apply SchwartzMap.ext
  intro t
  rw [timeDilate, dif_neg h,timeDilate, dif_neg (by norm_num : (2:ℝ) ≠ 0),
    timeDilate, dif_neg (mul_ne_zero (by norm_num) h)]
  change K • ((2 : ℝ) • timeLow (2*(K*t))) = (2*K) • timeLow (2*K*t)
  rw [smul_smul,mul_comm K,mul_assoc]

end XuGap
