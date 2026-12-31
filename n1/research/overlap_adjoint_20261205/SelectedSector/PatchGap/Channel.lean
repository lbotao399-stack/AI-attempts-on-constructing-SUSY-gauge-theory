import PatchGap.Mix

/-! Undo the actual nonzero scalar factor with its sign. Orthogonality controls the squared row cost with the reciprocal squared and no color multiplicity. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Sprint19 Matrix
variable [NeZero n] {I F : Type} [Fintype F] {R : ℕ}
    {a : F → Coordinate n} {x : Coordinate n} {W : Windows I (Coordinate n)}
    {V : Rows (Coordinate n) F} {Z : Link n → Matrix (Fin 3) (Fin 3) ℝ}
    {Q : ActualNativeAdditiveAxialCurl851.Cochain n → ℝ}
    {A D t : ℝ}

theorem mix (labels : Fin 3 ↪ F) (amp : ℝ) (g : SU2) (c : Fin 3)
    (J : Fin 3 → Coordinate n → ℝ) (hne : amp ≠ 0) (hamp : (amp⁻¹)^2 ≤ A^2)
    (hn : ∀ i, near R x (a (labels i))) (hv : ∀ i z, V.L (labels i) z = amp * J i z)
    (error : ∀ z ∈ W.active, near R x z →
      |(∑ i, rot g c i * J i z) - component Z x Q z| ≤ D*t)
    (equal : ∀ z ∈ W.active, ¬near R x z →
      (∑ i, rot g c i * J i z) = component Z x Q z) :
    Compare W V a R Z x A D t Q := by
  let d := fun i => amp⁻¹ * rot g c i
  have cost : (∑ j ∈ neighborhood R a x, (weights labels d j)^2) ≤ A^2 := by
    rw [three labels d hn (fun _ v => v^2) (by simp)]
    simp only [d,mul_pow,← Finset.mul_sum,row_sum,mul_one]
    exact hamp
  have b (z : Coordinate n) : combine V a R x (weights labels d) z = ∑ i, rot g c i * J i z := by
    rw [combine,three labels d hn (fun j v => v * V.L j z) (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv]
    dsimp [d]
    field_simp
  refine ⟨weights labels d,cost,?_,?_⟩
  · intro z hz h
    rw [b,abs_sub_comm]
    exact error z hz h
  intro z hz h
  rw [b,equal z hz h]

theorem zero_compare (ht : 0 ≤ D*t) : Compare W V a R Z x A D t (fun _ => 0) := by
  refine ⟨fun _ => 0,by simpa using sq_nonneg A,?_,?_⟩
  · intros
    simpa [component,combine] using ht
  intros
  simp [component,combine]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.mix
#print axioms XuGap.PatchGap.zero_compare
