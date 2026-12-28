import LocalBounds.CanonicalTranslation

/-!
# Resolving scalar translation characters from four line derivatives

The negative sign matches Motion.U and the positive Fourier convention
of Spectral.phase. The proof does not assume a logarithm of a character.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

open Spectral

theorem Compose.scalar_character (f : ℝ → ℂ) (zero : f 0 = 1)
    (add : ∀ x y, f (x+y) = f x * f y) (c : ℂ) (hd : HasDerivAt f c 0) (t : ℝ) :
    f t = Complex.exp ((t:ℂ) * c) := by
  have h (a : ℝ) : HasDerivAt f (f a*c) a := by
    have g : HasDerivAt (fun x => f a * f x) (f a*c) (a-a) := by
      rw [sub_self]
      exact hd.const_mul _
    have eq : (fun x => f a * f (x-a)) = f := by
      funext x
      rw [← add,add_sub_cancel]
    have d := g.comp_sub_const a a
    rwa [eq] at d
  let F (u : ℝ) := f u * Complex.exp ((u:ℂ) * (-c))
  have d (a : ℝ) : HasDerivAt F 0 a := by
    have e : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 a := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' a).ofReal_comp
    have p := (h a).mul (e.mul_const (-c)).cexp
    convert p using 1
    ring
  have k := is_const_of_deriv_eq_zero (fun a => (d a).differentiableAt)
    (fun a => (d a).deriv) t 0
  have q := congrArg (fun z => z * Complex.exp ((t:ℂ) * c)) k
  dsimp only [F] at q
  simpa only [zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,mul_assoc,
    ← Complex.exp_add,mul_neg,neg_add_cancel,neg_zero,zero_add,mul_one] using q

theorem Compose.four_character (f : Spacetime → ℂ) (zero : f 0 = 1)
    (add : ∀ x y, f (x+y) = f x * f y) (k : Spacetime)
    (hd : ∀ i, HasDerivAt (fun t : ℝ => f (t • Hook.e i)) (-Complex.I * (k i:ℂ)) 0)
    (x : Spacetime) : f x = phase (Spectral.split (-x)) (Spectral.split k) := by
  have axis (i : Fin 4) :
      f (x i • Hook.e i) = Complex.exp ((x i:ℂ) * (-Complex.I * (k i:ℂ))) := by
    refine scalar_character (fun t => f (t • Hook.e i)) ?_ ?_ _ (hd i) _
    · simp only [zero_smul,zero]
    · intro a b
      simp only [add_smul,add]
  have sum (s : Finset (Fin 4)) :
      f (∑ i ∈ s, x i • Hook.e i) = ∏ i ∈ s, f (x i • Hook.e i) := by
    induction s using Finset.induction_on with
    | empty => simp [zero]
    | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,add,ih]
  have h := sum Finset.univ
  rw [spacetime_sum] at h
  rw [h,phase]
  change _ = Complex.exp ((nullFreq (Spectral.split k) (-x):ℂ) * Complex.I)
  rw [coordinates_freq,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [axis,Pi.neg_apply,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 1
  ring

#print axioms XuGap.Compose.scalar_character
#print axioms XuGap.Compose.four_character
end XuGap
