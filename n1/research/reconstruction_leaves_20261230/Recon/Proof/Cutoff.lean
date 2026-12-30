import Recon.Stmt.Tube

/-! # The node `Cutoff`: `β(p) = θ(p⁰) θ((p⁰)² - |p|²)` with a smooth step `θ` -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes

namespace Recon

theorem cutoff : Cutoff := by
  obtain ⟨θ, tθ, -, θ0, θ1⟩ := Band.exists_step (a := -1) (b := 0) (by norm_num)
  let q : E4 → E4 := fun p => (p 0 * p 0 - ∑ k : Fin 3, p k.succ * p k.succ) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have c (i : Fin 4) : (fun p : E4 => p i).HasTemperateGrowth := (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth
  have s : (fun p : E4 => ∑ k : Fin 3, p k.succ * p k.succ).HasTemperateGrowth :=
    Function.HasTemperateGrowth.sum fun k _ => (c _).fun_mul (c _)
  have tq : q.HasTemperateGrowth := (((c 0).fun_mul (c 0)).fun_sub s).fun_smul (.const _)
  have q0 (p : E4) : q p 0 = p 0 ^ 2 - spaceSq p := by simp [q, spaceSq, pow_two]
  have tb : (fun p : E4 => ((θ p * θ (q p) : ℝ) : ℂ)).HasTemperateGrowth :=
    Function.HasTemperateGrowth.comp (g := Complex.ofReal) (by fun_prop) (tθ.fun_mul (tθ.comp tq))
  refine ⟨fun p => ((θ p * θ (q p) : ℝ) : ℂ), fun p hp => ?_, fun n => ?_, 3, fun p hp => ?_⟩
  · have h1 := θ1 p hp.1
    have h2 := θ1 (q p) (by rw [q0]; linarith [hp.2])
    simp only [h1, h2]; simp
  · have (S : Finset (Fin n)) : (fun p : Fin n → E4 => ∏ j ∈ S, ((θ (p j) * θ (q (p j)) : ℝ) : ℂ)).HasTemperateGrowth := by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using Function.HasTemperateGrowth.const (1 : ℂ)
      | insert j S hj ih =>
        simp only [Finset.prod_insert hj]
        exact (tb.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E4) j).hasTemperateGrowth).fun_mul ih
    exact this _
  · have a : -1 < p 0 := by by_contra h; have := θ0 p (not_lt.mp h); exact hp (by simp only [this]; simp)
    have b : -1 < p 0 ^ 2 - spaceSq p := by
      rw [← q0]; by_contra h; have := θ0 (q p) (not_lt.mp h); exact hp (by simp only [this]; simp)
    refine Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

example : Cutoff := cutoff

end Recon
