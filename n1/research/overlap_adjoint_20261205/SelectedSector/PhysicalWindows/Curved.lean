import PhysicalWindows.Energy

/-! The input is an entrywise comparison on active columns only. One estimate covers both an oriented curl and a rooted bond. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}
variable {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

open Matrix
variable {x : Coordinate n} {Z : Link n → Matrix (Fin 3) (Fin 3) ℝ}
variable [Fintype F] {W : Windows I (Coordinate n)} {V : Rows (Coordinate n) F}
    {a : F → Coordinate n} {R : ℕ} {A D t : ℝ} {w : F → ℝ}

theorem Compare.bound (h : Compare W V a R Z x A D t Q)
    (hc : colors W.active) (hl : entries Q) (u : Coordinate n → ℝ) :
    (Q (slice W.active (turn Z x.1 u) x.2))^2 ≤ rowCost W V a R x A D t u := by
  obtain ⟨w,hw,price,outside⟩ := h
  rw [decomposition hc hl outside]
  let v := fun j => selectedLinearValue W V j u
  let d := defect W V a R Z x Q w
  let p := project W.active u
  let S := neighborhood R a x
  let T := neighborhood R id x
  have b : (∑ j ∈ S, w j * v j)^2 ≤ A^2 * rowEnergy W V a R x u :=
    (Finset.sum_mul_sq_le_sq_mul_sq S w v).trans
      (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have e : (∑ z ∈ T, (p z)^2) = localEnergy W R x u := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : z ∈ W.active <;> simp [p,project,h]
  have k : (∑ z ∈ T, d z * p z)^2 ≤
      (multiplicity R:ℝ)*(D*t)^2 * localEnergy W R x u := by
    rw [← e]
    exact (Finset.sum_mul_sq_le_sq_mul_sq T d p).trans
      (mul_le_mul_of_nonneg_right (defect_cap price)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  unfold rowCost
  nlinarith only [b,k,sq_nonneg ((∑ j ∈ S, w j * v j) - ∑ z ∈ T, d z * p z)]

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.Compare.bound
