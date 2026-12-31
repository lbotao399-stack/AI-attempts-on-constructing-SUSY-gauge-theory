import ChargeLimit.MinorSmear

/-! A localized estimate that keeps the physical scale of an
unnormalized test, including when only the points where it is nonzero
are controlled. The mesh at the scale of the profile is a/r. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}

lemma sample_scale (r a : ℝ) (x : Fin k → Lattice N) :
    sample (a/r) x = r⁻¹ • sample a x := by
  funext i
  ext j
  simp [sample,position,div_eq_inv_mul,mul_assoc]

lemma volume_scale (hr : 0 < r) (a : ℝ) (F : (Fin k → Lattice N) → ℂ) :
    Cubes.sum a F = (r:ℂ)^(4*k) * Cubes.sum (a/r) F := by
  rw [Cubes.sum,Cubes.sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← mul_pow,Complex.ofReal_div,mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.mpr hr.ne')]

lemma localized {K B : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ B)
    {f : 𝓢(Points k,ℂ)} (hf : Controls (degree k) 0 f K)
    {E : (Fin k → Lattice N) → ℂ}
    (he : ∀ x, f (sample a x) ≠ 0 → ‖E x‖ ≤ B) :
    ‖Cubes.sum a (fun x => f (sample a x) * E x)‖ ≤
      (3^degree k * K * B) * mass k := by
  classical
  let G (x : Fin k → Lattice N) := if f (sample a x) = 0 then 0 else E x
  have hG (x) : ‖G x‖ ≤ B := by
    unfold G
    split
    · rwa [norm_zero]
    next h => exact he x h
  have hw : (fun x => f (sample a x) * E x) = fun x => f (sample a x) * G x := by
    funext x
    by_cases h : f (sample a x) = 0 <;> simp [G,h]
  rw [hw]
  exact Minor.step_bound ha ha' hf hb hG

end ChargeLimit.Ultraviolet
