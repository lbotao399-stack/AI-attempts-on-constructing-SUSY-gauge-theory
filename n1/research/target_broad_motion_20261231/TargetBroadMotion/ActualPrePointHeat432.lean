import TargetBroadMotion.ActualSlabDyadicNorm432
import TargetBroadOSCore.ActualHalfDisjoinedOSCore432

/-! Pre-point (smeared word functional `W : Word V → ℂ`) version of
Packet 201 `ActualSlabQuotientCarrier432.actualAdjointDescends` and
`ActualHeatFromSelectedWords432.{actualShiftDescends, actualShiftSemigroup,
actualShiftLongBoundFromWordPairs, actualShiftContraction}`.
Reconstructed directly from `origin/main` Packet 201 by replacing
`value G` with `W : Word V → ℂ` (as referenced by Packet 218
`ActualHalfDisjoined{Continuity,Spatial,CoreMotion}432`). -/
namespace TargetReconstruction.Reconstruction.ActualSelected
open Paper Complex Filter
open scoped Topology BigOperators InnerProductSpace ComplexConjugate NNReal
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Explicit factorization through the actual surjective word read. -/
private theorem factorThroughRead {F : Type} [AddCommGroup F] [Module ℂ F]
    (read L : F →ₗ[ℂ] H) (hs : Function.Surjective read)
    (hk : ∀ x, read x = 0 → L x = 0) :
    ∃ A : H →ₗ[ℂ] H, ∀ x, A (read x) = L x := by
  let choice (v : H) := Classical.choose (hs v)
  have hc (v : H) : read (choice v) = v := Classical.choose_spec (hs v)
  have same (a b : F) (h : read a = read b) : L a = L b := by
    have hz := hk (a - b) (by rw [map_sub, h, sub_self])
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  let A : H →ₗ[ℂ] H :=
    { toFun := fun v => L (choice v)
      map_add' := by
        intro x y
        rw [← map_add]
        apply same
        rw [hc, map_add, hc, hc]
      map_smul' := by
        intro c x
        change L (choice (c • x)) = c • L (choice x)
        rw [← map_smul]
        apply same
        rw [hc, map_smul, hc] }
  refine ⟨A, ?_⟩
  intro x
  apply same
  exact hc (read x)

/-- Verbatim from Packet 201 `ActualSlabQuotientCarrier432`: if two
linear operations are adjoint on free finite words, each sends the
null kernel of `read` to zero and both descend to linear maps on `H`. -/
theorem actualAdjointDescends
    {F : Type} [AddCommGroup F] [Module ℂ F]
    (read L Lstar : F →ₗ[ℂ] H) (hread : Function.Surjective read)
    (pair : ∀ x y : F, ⟪L x, read y⟫_ℂ = ⟪read x, Lstar y⟫_ℂ) :
    ∃ A Astar : H →ₗ[ℂ] H, (∀ x, A (read x) = L x) ∧
      (∀ x, Astar (read x) = Lstar x) ∧ ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, Astar y⟫_ℂ := by
  have hk (x : F) (hx : read x = 0) : L x = 0 := by
    obtain ⟨y, hy⟩ := hread (L x)
    have h := pair x y
    rw [hx, hy, inner_zero_left] at h
    exact inner_self_eq_zero.mp h
  have hks (y : F) (hy : read y = 0) : Lstar y = 0 := by
    obtain ⟨x, hx⟩ := hread (Lstar y)
    have h := pair x y
    rw [hy, hx, inner_zero_right] at h
    exact inner_self_eq_zero.mp h.symm
  obtain ⟨A, hA⟩ := factorThroughRead read L hread hk
  obtain ⟨Astar, hAstar⟩ := factorThroughRead read Lstar hread hks
  refine ⟨A, Astar, hA, hAstar, ?_⟩
  intro x y
  obtain ⟨p, rfl⟩ := hread x
  obtain ⟨q, rfl⟩ := hread y
  rw [hA, hAstar]
  exact pair p q

namespace PrePoint

omit [AddCommGroup V] [Module ℂ V] in
/-- Actual one-time shift descends by its exact reflected Gram symmetry
for a general smeared word functional `W : Word V → ℂ`. -/
theorem actualShiftDescends
    (W : Word V → ℂ) (vec : Word V → H) (shift refl : Word V → Word V)
    (ok : Word V → Prop)
    (hshift : ∀ w, ok w → ok (shift w))
    (hGram : ∀ u w, ok u → ok w → ⟪vec u, vec w⟫_ℂ = W (refl u ++ w))
    (sym : ∀ u w, ok u → ok w → W (refl (shift u) ++ w) =
      W (refl u ++ shift w))
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : {w : Word V // ok w} => vec w.val))) :
    ∃ A : H →ₗ[ℂ] H, (∀ w, ok w → A (vec w) = vec (shift w)) ∧
      ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  classical
  let I := {w : Word V // ok w}
  let read : (I →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ (fun w => vec w.val)
  let L : (I →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ (fun w => vec (shift w.val))
  have hp (x y : I →₀ ℂ) : ⟪L x, read y⟫_ℂ = ⟪read x, L y⟫_ℂ := by
    simp only [L, read, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun u _ => congrArg (y u * ·) (Finset.sum_congr rfl fun w _ => ?_)
    rw [hGram _ _ (hshift _ w.2) u.2, hGram _ _ w.2 (hshift _ u.2),
      sym _ _ w.2 u.2]
  obtain ⟨A, B, hA, hB, hab⟩ := actualAdjointDescends read L L span hp
  have he : A = B := by
    ext x
    obtain ⟨a, rfl⟩ := span x
    change A (read a) = B (read a)
    rw [hA, hB]
  refine ⟨A, ?_, ?_⟩
  · intro w hw
    simpa only [read, L, Finsupp.linearCombination_single, one_smul] using
      hA (Finsupp.single (⟨w, hw⟩ : I) 1)
  · simpa only [← he] using hab

omit [AddCommGroup V] [Module ℂ V] in
/-- Exact time-translation semigroup on the same admitted core for `W`. -/
theorem actualShiftSemigroup
    (W : Word V → ℂ) (vec : Word V → H) (shift : ℝ≥0 → Word V → Word V)
    (refl : Word V → Word V) (ok : Word V → Prop)
    (hshift : ∀ t w, ok w → ok (shift t w))
    (shift0 : ∀ w, shift 0 w = w)
    (shiftAdd : ∀ s t w, shift (s + t) w = shift s (shift t w))
    (hGram : ∀ u w, ok u → ok w → ⟪vec u, vec w⟫_ℂ = W (refl u ++ w))
    (sym : ∀ t u w, ok u → ok w → W (refl (shift t u) ++ w) =
      W (refl u ++ shift t w))
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : {w : Word V // ok w} => vec w.val))) :
    ∃ T : ℝ≥0 → H →ₗ[ℂ] H,
      (∀ t w, ok w → T t (vec w) = vec (shift t w)) ∧
      (∀ t x y, ⟪T t x, y⟫_ℂ = ⟪x, T t y⟫_ℂ) ∧
      T 0 = 1 ∧ ∀ s t, T (s + t) = T s * T t := by
  classical
  choose T hT hs using fun t => actualShiftDescends W vec (shift t) refl ok
    (hshift t) hGram (sym t) span
  have extWord (A B : H →ₗ[ℂ] H)
      (he : ∀ w, ok w → A (vec w) = B (vec w)) : A = B := by
    ext x
    obtain ⟨r, rfl⟩ := span x
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact Finset.sum_congr rfl fun w _ => congrArg (fun y => r w • y) (he w.val w.2)
  refine ⟨T, hT, hs, ?_, ?_⟩
  · apply extWord
    intro w hw
    rw [hT _ _ hw, shift0]
    rfl
  · intro s t
    apply extWord
    intro w hw
    rw [hT _ _ hw, shiftAdd, Module.End.mul_apply, hT _ _ hw,
      hT _ _ (hshift _ _ hw)]

omit [AddCommGroup V] [Module ℂ V] in
/-- Long-time diagonal bound on every finite vector from `W` long-time pair bounds. -/
theorem actualShiftLongBoundFromWordPairs
    (W : Word V → ℂ) (vec : Word V → H) (shift : ℝ≥0 → Word V → Word V)
    (refl : Word V → Word V) (ok : Word V → Prop) (T : ℝ≥0 → H →ₗ[ℂ] H)
    (hshift : ∀ t w, ok w → ok (shift t w))
    (hT : ∀ t w, ok w → T t (vec w) = vec (shift t w))
    (hGram : ∀ u w, ok u → ok w → ⟪vec u, vec w⟫_ℂ = W (refl u ++ w))
    (span : ∀ ψ : H, ∃ (m : ℕ) (c : Fin m → ℂ) (w : Fin m → Word V),
      (∀ i, ok (w i)) ∧ ψ = ∑ i, c i • vec (w i))
    (source : ∀ u w, ok u → ok w → ∃ C : ℝ, ∀ t : ℝ≥0,
      ‖W (refl u ++ shift t w)‖ ≤ C) :
    ∀ ψ, ∃ C : ℝ, ∀ t : ℝ≥0, ‖⟪ψ, T t ψ⟫_ℂ‖ ≤ C := by
  intro ψ
  obtain ⟨m, c, w, hw, rfl⟩ := span ψ
  choose C hC using fun i j : Fin m => source (w i) (w j) (hw i) (hw j)
  refine ⟨∑ i, ∑ j, ‖c i‖ * ‖c j‖ * C i j, ?_⟩
  intro t
  have he : ⟪∑ i, c i • vec (w i), T t (∑ j, c j • vec (w j))⟫_ℂ =
      ∑ i, ∑ j, conj (c i) * c j * W (refl (w i) ++ shift t (w j)) := by
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT _ _ (hw j), hGram _ _ (hw i) (hshift _ _ (hw j))]
    ring
  rw [he]
  calc
    _ ≤ ∑ i, ∑ j, ‖conj (c i) * c j * W (refl (w i) ++ shift t (w j))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hC i j t) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Boundedness of long translations gives contraction of every descended shift. -/
theorem actualShiftContraction
    (T : ℝ≥0 → H →ₗ[ℂ] H)
    (hT0 : T 0 = 1) (hAdd : ∀ s t, T (s + t) = T s * T t)
    (hs : ∀ t x y, ⟪T t x, y⟫_ℂ = ⟪x, T t y⟫_ℂ)
    (longBound : ∀ ψ, ∃ C : ℝ, ∀ t : ℝ≥0, ‖⟪ψ, T t ψ⟫_ℂ‖ ≤ C) :
    ∀ t ψ, ‖T t ψ‖ ≤ ‖ψ‖ := by
  intro t
  have hpow (s : ℝ≥0) (n : ℕ) : (T s) ^ n = T (n • s) := by
    induction n with
    | zero => simp [hT0]
    | succ n ih => rw [pow_succ, ih, add_nsmul, one_nsmul, hAdd]
  have hnorm := ActualSlab.actualSlabCoreNorm (T t) (T t) (hs t)
    1 zero_lt_one (by
      intro ψ _
      obtain ⟨C, hC⟩ := longBound ψ
      refine ⟨C, Eventually.of_forall fun i => ?_⟩
      rw [ActualSlab.slabB, ← hAdd, hpow]
      simpa using (Complex.re_le_norm _).trans (hC ((2 ^ i : ℕ) • (t + t))))
  simpa using hnorm

end PrePoint
end
end TargetReconstruction.Reconstruction.ActualSelected
