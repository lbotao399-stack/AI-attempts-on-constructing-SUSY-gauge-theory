import XuGap.SharpLowBorel
import XuGap.Sprint07PathObserver

/-!
# From the held coefficients and transports to the random path operator
-/

noncomputable section
open LinearMap XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J] [DecidableEq J]

theorem of_columns (B : Ω → EuclideanSpace ℂ J →ₗ[ℂ] EuclideanSpace ℂ I)
    (h : ∀ x i, Measurable fun ω => B ω x i) : Borel B := by
  let W := EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ I
  let L : (I → J → ℂ) →ₗ[ℂ] W :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap.comp
      (Matrix.ofLinearEquiv ℂ).toLinearMap
  have hL : Continuous L := L.continuous_of_finiteDimensional
  let C := fun ω => Matrix.toEuclideanLin.symm (B ω)
  have hC : Measurable (fun ω i j => C ω i j) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact h ((WithLp.equiv 2 (J → ℂ)).symm (Pi.single j 1)) i
  have he : (fun ω => (B ω).toContinuousLinearMap) =
      (fun ω => L (fun i j => C ω i j)) := by
    funext ω
    change _ = (Matrix.toEuclideanLin (C ω)).toContinuousLinearMap
    rw [show Matrix.toEuclideanLin (C ω) = B ω from
      Matrix.toEuclideanLin.apply_symm_apply (B ω)]
  rw [Borel,he]
  exact hL.measurable.comp hC

variable {n m : ℕ} {A : Type*} [Fintype A]
    (p : Ω → Site m → Site n × A → ℝ)
    (T : Ω → Site m → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b : ℝ) (σ : Ω → ℝ)

theorem paths_borel (hp : ∀ r a, Measurable fun ω => p ω r a)
    (ht : ∀ r a x i, Measurable fun ω => T ω r a x i) (hs : Measurable σ) :
    Borel (fun ω => retained (p ω) (T ω) b (σ ω)) := by
  apply of_columns
  intro x j
  change Measurable (fun ω =>
    (((σ ω * b^2 : ℝ) : ℂ) • ∑ a, (p ω j.1 a : ℂ) • T ω j.1 a (site a.1 x)) j.2)
  have hs' (v : Site n × A → Fibre) : (∑ a, v a) j.2 = ∑ a, v a j.2 := by
    let P : Fibre →ₗ[ℂ] ℂ := {
      toFun := fun y => y j.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    exact map_sum P v Finset.univ
  simp only [PiLp.smul_apply,hs',smul_eq_mul]
  refine (Complex.continuous_ofReal.measurable.comp
    (hs.mul measurable_const)).mul (Finset.measurable_sum _ ?_)
  intro a _
  exact (Complex.continuous_ofReal.measurable.comp (hp j.1 a)).mul (ht j.1 a _ _)

#print axioms XuGap.SharpLow.of_columns
#print axioms XuGap.SharpLow.paths_borel

end XuGap.SharpLow
