import Su2Construction.Hits

/-! Leibniz formula at arbitrary degree, including forbidden parities
and coincident or vanishing factors. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Measured

theorem hit_prod {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι]
    [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {p : ℝ → ι → 𝕜} {q : ι → 𝕜} (h : ∀ i, HasDerivAt (fun t => p t i) (q i) 0) :
    HasDerivAt (fun t => ∏ i, p t i) (productHit (p 0) q) 0 := by
  simpa only [productHit,smul_eq_mul] using
    HasDerivAt.finset_prod (u := Finset.univ) (f := fun i t => p t i) (f' := q) (fun i _ => h i)

variable {N k : ℕ}
theorem hit_word {A : ℝ → Matrix (Fin N) (Fin N) ℂ} {dA : Matrix (Fin N) (Fin N) ℂ}
    {f : ℝ → Fin k → Fin N → ℂ} {df : Fin k → Fin N → ℂ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (dA i j) 0)
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (df i j) 0) :
    HasDerivAt (fun t => orderedWord N k (A t) (f t)) (wordHit (A 0) dA (f 0) df) 0 := by
  by_cases hN : N = 0
  · simp only [orderedWord,wordHit,dif_pos hN]
    exact hasDerivAt_const _ _
  by_cases h : k ≤ N ∧ (N-k)%2 = 0
  · simp only [orderedWord,wordHit,dif_neg hN,if_pos h]
    apply HasDerivAt.div_const
    apply HasDerivAt.sum
    intro π _
    apply HasDerivAt.mul
    · apply HasDerivAt.const_mul
      apply hit_prod
      exact fun i => hf i _
    · apply hit_prod
      exact fun _ => hA _ _
  · simp only [orderedWord,wordHit,dif_neg hN,if_neg h]
    exact hasDerivAt_const _ _

theorem along_word {Ω : Type} [TopologicalSpace Ω] {T : LinkFlow Ω} {x : Ω}
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {f : Ω → Fin k → Fin N → ℂ}
    (hA : ∀ i j, Along T (fun y => A y i j) x)
    (hf : ∀ i j, Along T (fun y => f y i j) x) :
    Along T (fun y => orderedWord N k (A y) (f y)) x := by
  by_cases hN : N = 0
  · simp only [orderedWord,dif_pos hN]
    exact along_const _
  by_cases h : k ≤ N ∧ (N-k)%2 = 0
  · let r := (N-k)/2
    let iAt : ℕ → Fin N := fun i => ⟨i%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩
    let v := fun (π : Equiv.Perm (Fin N)) (j : Fin k) (y : Ω) =>
      f y j (π (iAt j.val))
    let p := fun (π : Equiv.Perm (Fin N)) (j : Fin r) (y : Ω) =>
      A y (π (iAt (k+2*j.val))) (π (iAt (k+2*j.val+1)))
    have hv (π : Equiv.Perm (Fin N)) := along_prod Finset.univ (v π) (T := T) (x := x)
      (fun i => hf i _)
    have hp (π : Equiv.Perm (Fin N)) := along_prod Finset.univ (p π) (T := T) (x := x)
      (fun _ => hA _ _)
    have hs : Along T (fun y => ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ):ℂ) *
        (∏ j, v π j y) * ∏ j, p π j y) x :=
      along_sum _ (fun π y => ((Equiv.Perm.sign π : ℤ):ℂ) * (∏ j, v π j y) * ∏ j, p π j y)
        (fun π => ((along_const _).times (hv π)).times (hp π))
    simp only [orderedWord,dif_neg hN,if_pos h,div_eq_mul_inv]
    exact hs.times (along_const _)
  · simp only [orderedWord,dif_neg hN,if_neg h]
    exact along_const _

end XuGap.Su2Construction
end
