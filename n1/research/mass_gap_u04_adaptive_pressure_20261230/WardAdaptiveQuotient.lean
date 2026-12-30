import XuGap.WardAdaptiveSlice
import XuGap.WardResolventPhysical
import XuGap.WardResolventRadius
import XuGap.WardGramIncrement

/-!
# Physical mass changes and the eighth power of their quotient
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def liftMass (v : ℝ) := WardResolvent.ordinary A (WardResolvent.probe v)

def ratio (v : ℝ) := liftMass A v ^ 2 / liftMass A (2*v)

variable {v : ℝ}

theorem liftMass_pos (hv : 0 < v) (hs : v < 1) : 0 < liftMass A v :=
  div_pos (pressure_pos _ _ (WardResolvent.probe_pos hv hs)) (WardResolvent.factor_pos _ _)

theorem ratio_pos (hv : 0 < v) (hs : 2*v < 1) : 0 < ratio A v :=
  div_pos (pow_pos (liftMass_pos A hv (by linarith)) _)
    (liftMass_pos A (by positivity) hs)

theorem liftMass_pow (hv : 0 < v) (hs : v < 1) :
    liftMass A v ^ 4 = ∏ i, shifted (levels A i) v := by
  rw [liftMass,WardResolvent.ordinary_power,WardResolvent.exact_mix hv hs]
  rfl

theorem ratio_eight (hv : 0 < v) (hs : 2*v < 1) :
    ratio A v ^ 8 = ∏ i, chord (levels A i) v ^ 2 := by
  have hr : ratio A v ^ 4 = ∏ i, chord (levels A i) v := by
    rw [ratio, div_pow, pow_right_comm, liftMass_pow A hv (by linarith),
      liftMass_pow A (by positivity) hs]
    simp only [chord, Finset.prod_div_distrib, Finset.prod_pow]
  rw [show (8:ℕ)=4*2 by decide,pow_mul,hr,Finset.prod_pow]

theorem mass_order (hv : 0 < v) (hs : 2*v < 1) (h : ∀ i, levels A i ≤ 1) :
    liftMass A v ≤ liftMass A (2*v) ∧
    liftMass A (2*v) ≤ 2^Fintype.card I * liftMass A v := by
  have hu : v < 1 := by linarith
  have hn (i : I) := (shifted_pos (levels_nonneg A i) (h i) hv).le
  constructor
  · apply le_of_pow_le_pow_left₀ (show 4 ≠ 0 by decide)
      (liftMass_pos A (by positivity) hs).le
    rw [liftMass_pow A hv hu,liftMass_pow A (by positivity) hs]
    refine Finset.prod_le_prod (fun i _ => hn i) ?_
    intro i _
    unfold shifted
    linarith [mul_nonneg hv.le (sub_nonneg.mpr (h i))]
  apply le_of_pow_le_pow_left₀ (show 4 ≠ 0 by decide)
    (mul_nonneg (by positivity) (liftMass_pos A hv hu).le)
  rw [mul_pow,pow_right_comm,liftMass_pow A hv hu,liftMass_pow A (by positivity) hs,
    ← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ =>
    (shifted_pos (levels_nonneg A i) (h i) (by positivity : 0 < 2*v)).le) ?_
  intro i _
  unfold shifted
  linarith [levels_nonneg A i, mul_nonneg hv.le (sub_nonneg.mpr (h i))]

#print axioms XuGap.WardAdaptive.liftMass
#print axioms XuGap.WardAdaptive.ratio
#print axioms XuGap.WardAdaptive.liftMass_pos
#print axioms XuGap.WardAdaptive.ratio_pos
#print axioms XuGap.WardAdaptive.liftMass_pow
#print axioms XuGap.WardAdaptive.ratio_eight
#print axioms XuGap.WardAdaptive.mass_order

end XuGap.WardAdaptive
