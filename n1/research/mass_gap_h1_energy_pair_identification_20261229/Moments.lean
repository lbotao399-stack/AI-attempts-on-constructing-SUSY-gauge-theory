import EnergyPair.Buffer
import XuGap.BufferLog

/-!
# Recover the polynomially weighted buffer from integer time moments

The polynomials depend only on m and the approximation index. Clipping
the logarithm before approximation avoids any endpoint assumption at zero.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Polynomial
namespace XuGap.EnergyPair

set_option maxHeartbeats 700000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H)

def momentSymbol (P : ℝ[X]) (p : FourMomentum) : ℂ :=
  Complex.ofReal (P.eval (bufferValue p))

theorem moment_bounded (P : ℝ[X]) : BoundedSymbol (momentSymbol P) := by
  have h := P.continuous
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.continuousOn
  refine ⟨(Complex.continuous_ofReal.comp (h.comp bufferValue_continuous)).measurable,
    K,fun p => ?_⟩
  rw [momentSymbol,Complex.norm_real]
  exact hK _ (bufferValue_mem p)

theorem time_power (i : ℕ) :
    BoundedSymbol (fun p => (bufferSymbol p)^i) ∧
    J.read (fun p => (bufferSymbol p)^i) = J.buffer^i := by
  induction i with
  | zero =>
    simp only [pow_zero]
    exact ⟨⟨measurable_const,1,fun _ => norm_one.le⟩,J.one⟩
  | succ i ih =>
    simp only [pow_succ]
    exact ⟨ih.1.product bufferSymbol_bounded,by rw [J.mul ih.1 bufferSymbol_bounded, ih.2]; rfl⟩

theorem moment_identity (P : ℝ[X]) (x y : H) :
    (P.sum fun j a => (a:ℂ) * ⟪x,(J.buffer^j) y⟫_ℂ) =
    ⟪x,J.read (momentSymbol P) y⟫_ℂ := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    have u := J.sub ((moment_bounded P).plus (moment_bounded Q)) (moment_bounded Q)
    simp only [add_sub_cancel_right] at u
    have e : momentSymbol (P+Q) = fun p => momentSymbol P p + momentSymbol Q p := by
      funext p
      simp [momentSymbol]
    rw [Polynomial.sum_add_index _ _ _ (by simp) (by simp [add_mul]),hp,hq,e,
      sub_eq_iff_eq_add.mp u.symm,ContinuousLinearMap.add_apply,inner_add_right]
  | monomial i a =>
    have e : momentSymbol (Polynomial.monomial i a) =
        fun p => (a:ℂ) * (bufferSymbol p)^i := by
      funext p
      simp [momentSymbol,Polynomial.eval_monomial,bufferSymbol,bufferValue]
    rw [Polynomial.sum_monomial_index _ _ (by simp),e,J.scale _ (time_power J i).1,
      (time_power J i).2,ContinuousLinearMap.smul_apply,inner_smul_right]

def clipHeat (m n : ℕ) (s : ℝ) : ℝ := (1+bufferEnergy n s)^m * s

def approximates (m : ℕ) (P : ℕ → ℝ[X]) : Prop :=
  ∀ n : ℕ, ∀ s ∈ Icc (0:ℝ) 1, |(P n).eval s - clipHeat m n s| ≤ 1/((n:ℝ)+1)

theorem polynomials (m : ℕ) : ∃ P, approximates m P := by
  have hc (n : ℕ) : Continuous (clipHeat m n) :=
    ((continuous_const.add (bufferEnergy_cont n)).pow m).mul continuous_id
  choose P hP using fun n : ℕ => exists_polynomial_near_of_continuousOn 0 1
    (clipHeat m n) (hc n).continuousOn (1/((n:ℝ)+1)) (by positivity)
  exact ⟨P,fun n s hs => (hP n s hs).le⟩

theorem clip_le (m n : ℕ) (p : FourMomentum) :
    ‖(clipHeat m n (bufferValue p):ℂ)‖ ≤ ‖heatSymbol m p‖ := by
  rw [clipHeat,bufferEnergy_value,heatSymbol,Complex.norm_real,Complex.norm_real]
  have ha : 0 ≤ max p.1 0 := le_max_right _ _
  have hb : 0 ≤ min (max p.1 0) (n:ℝ) := le_min ha (by positivity)
  unfold bufferValue
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one hb)
    (add_le_add_left (min_le_left _ _) _) m) (Real.exp_pos _).le

theorem strong_time {m : ℕ} {P : ℕ → ℝ[X]} (h : approximates m P) (x : H) :
    Tendsto (fun n => J.read (momentSymbol (P n)) x) atTop (𝓝 (heat J m x)) := by
  obtain ⟨K,hK⟩ := (heat_bounded m).2
  have err (n : ℕ) (p : FourMomentum) :
      ‖momentSymbol (P n) p - (clipHeat m n (bufferValue p):ℂ)‖ ≤ 1/((n:ℝ)+1) := by
    rw [momentSymbol,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h n _ (bufferValue_mem p)
  refine J.strong (fun n => momentSymbol (P n)) (heatSymbol m)
    (fun n => moment_bounded _) (heat_bounded m) (K := 1+(K+K)) ?_ ?_ x
  · intro n p
    refine (norm_sub_le_norm_sub_add_norm_sub _ (clipHeat m n (bufferValue p):ℂ) _).trans ?_
    exact add_le_add ((err n p).trans (div_le_self zero_le_one (by simp)))
      ((norm_sub_le _ _).trans (add_le_add ((clip_le _ _ p).trans (hK _)) (hK _)))
  intro p
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (max p.1 0))] with n hn
  have v := err n p
  rw [clipHeat,bufferEnergy_value,min_eq_left hn] at v
  exact v

theorem square_time (P : ℝ[X]) (x : H) :
    (⟪x,J.read (momentSymbol (P^2)) x⟫_ℂ).re = ‖J.read (momentSymbol P) x‖^2 := by
  have e : momentSymbol (P^2) =
      fun p => star (momentSymbol P p) * momentSymbol P p := by
    funext p
    simp [momentSymbol,sq,Complex.star_def]
  have f : BoundedSymbol (fun p => star (momentSymbol P p)) := by
    simpa only [momentSymbol,Complex.star_def,Complex.conj_ofReal] using moment_bounded P
  rw [e,J.mul f (moment_bounded P),ContinuousLinearMap.mul_apply,
    ← J.starLaw (moment_bounded P)]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (J.read (momentSymbol P) x)

#print axioms XuGap.EnergyPair.momentSymbol
#print axioms XuGap.EnergyPair.moment_bounded
#print axioms XuGap.EnergyPair.time_power
#print axioms XuGap.EnergyPair.moment_identity
#print axioms XuGap.EnergyPair.clipHeat
#print axioms XuGap.EnergyPair.approximates
#print axioms XuGap.EnergyPair.polynomials
#print axioms XuGap.EnergyPair.clip_le
#print axioms XuGap.EnergyPair.strong_time
#print axioms XuGap.EnergyPair.square_time

end XuGap.EnergyPair
