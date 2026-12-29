import XuGap.Sprint23ConnMultimark

/-! Extract both marks from the same finite packing polynomial. With square-zero
α, β the activity is a + β q + α (p + β b). First take the α coefficient
divided by the α-constant in the β algebra, then take its β coefficient.
This computes the mixed formal logarithm without choosing a logarithm branch. -/
noncomputable section
namespace XuGap.Sprint23
open Finset Ring TrivSqZeroExt
variable {I V R : Type*} [DecidableEq V] [NormedCommRing R]
variable (X : I → Finset V) (a p q b : I → R) (A : Finset I)

def commonLog : R :=
  (insertion X (constantPart a + linearPart q) (constantPart p + linearPart b) A *
    inverse (gas X (constantPart a + linearPart q) A)).snd

theorem dual_avoid (ha : IsUnit (gas X a A)) (D : Finset V) :
    avoid X (constantPart a + linearPart q) A D =
      inl (avoid X a A D) + inr (covariance X a q A D) := by
  have hi : IsUnit (inl (gas X a A) : TrivSqZeroExt R R) := ha.map (inlHom R R)
  have he : inverse (inl (gas X a A) : TrivSqZeroExt R R) = inl (inverse (gas X a A)) := by
    rw [← mul_one (inverse _), inverse_mul_eq_iff_eq_mul _ _ _ hi,
      inl_mul_inl, mul_inverse_cancel _ ha, inl_one]
  have h := mixed_covariance X a q A D ha
  simp only [mixed] at h
  rw [sub_eq_iff_eq_add.mp h, add_comm (inr _)]
  congr 1
  unfold avoid
  rw [gas_constant, gas_constant, he, inl_mul_inl]

theorem common_log_split (hx : ∀ i ∈ A, (X i).Nonempty) (ha : IsUnit (gas X a A)) :
    commonLog X a p q b A =
      insertion X a b A * inverse (gas X a A) + ∑ j ∈ A, p j * covariance X a q A (X j) := by
  unfold commonLog
  rw [log_insertion X _ _ A hx, log_insertion X _ _ A hx, snd_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [dual_avoid X a q A ha]
  simp [constantPart, linearPart, smul_eq_mul, add_comm]

theorem common_log_pairs (hx : ∀ i ∈ A, (X i).Nonempty) (ha : IsUnit (gas X a A)) :
    commonLog X a p q b A =
      (∑ j ∈ A, b j * avoid X a A (X j)) +
        ∑ j ∈ A, ∑ i ∈ A, p j * q i * pairKernel X a A (X j) (X i) :=
  (common_log_split X a p q b A hx ha).trans (split_mixed X a p q A b hx)

variable [Fintype I] [DecidableEq I] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
variable [NormOneClass R] {O : Type*} [DecidableEq O]
variable {X A} {o : I → O} {n : I → ℕ} {u v C : ℝ}

/-- Direct bound on the exact common logarithm after removing transport of
the already mixed input. Restrict p to any desired rooted subset by zeroing
it elsewhere. No hypothesis on the size of the transported b is needed. -/
theorem common_log_birth (hu : 0 < u) (hu' : u ≤ 1) (hv : 4*u*v ≤ 1)
    (hC : 0 ≤ C) (hc : Cover A X o n v C)
    {g₀ g₂ : ℝ} (h₀ : 0 ≤ g₀) (h₂ : 0 ≤ g₂)
    (ha : rooted A o n a g₀) (hq : rooted A o n q g₂) (hs : 300*C*g₀ ≤ u/16)
    (r : V → ℝ) (s : ℝ)
    (hdiam : ∀ i ∈ A, ∀ x ∈ X i, ∀ y ∈ X i, r x - r y ≤ (n i:ℝ)/2)
    (hr : ∀ i ∈ A, q i ≠ 0 → ∀ x ∈ X i, r x ≤ (n i:ℝ)/2)
    (hl : ∀ j ∈ A, p j ≠ 0 → ∀ x ∈ X j, s - (n j:ℝ)/2 ≤ r x) :
    IsUnit (gas X a A) ∧
    ‖commonLog X a p q b A - insertion X a b A * inverse (gas X a A)‖ ≤
      (4800*C/u) * Real.exp (-s) * g₂ * ∑ j ∈ A, ‖p j‖ * Real.exp (n j:ℝ) := by
  classical
  let B := A.filter fun j => p j ≠ 0
  have hb : B ⊆ A := filter_subset _ _
  obtain ⟨ia,h⟩ := absolute_pairs a hu hu' hv hC hc q h₀ h₂ ha hq hs B p X n
    (fun j hj => hc.size j (hb hj)) r s hdiam hr
    (fun j hj => hl j (hb hj) (mem_filter.mp hj).2)
  refine ⟨ia, ?_⟩
  rw [common_log_split X a p q b A hc.live ia,add_sub_cancel_left]
  have eq : (∑ j ∈ B, p j * covariance X a q A (X j)) =
      ∑ j ∈ A, p j * covariance X a q A (X j) := by
    refine sum_subset hb fun j hj hm => ?_
    have hp : p j = 0 := by_contra fun hn => hm (mem_filter.mpr ⟨hj,hn⟩)
    rw [hp,zero_mul]
  rw [← eq]
  refine (norm_sum_le _ _).trans (le_trans ?_ (h.trans ?_))
  · refine sum_le_sum fun j _ => ?_
    rw [covariance_pairs X a q A (X j) hc.live,mul_sum]
    simp only [mul_assoc]
    exact norm_sum_le _ _
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hb (fun j _ _ => by positivity)) (by positivity)

end XuGap.Sprint23
#print axioms XuGap.Sprint23.commonLog
#print axioms XuGap.Sprint23.dual_avoid
#print axioms XuGap.Sprint23.common_log_split
#print axioms XuGap.Sprint23.common_log_pairs
#print axioms XuGap.Sprint23.common_log_birth
