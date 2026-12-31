import ChargeLimit.BlockErgodic

/-! Distinctness and normalization in the decomposition. No component
of zero weight and no duplicate is introduced. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Vacua.Frame
open Physical Ordered
variable {T : QuantumTheory} {W : SectorBase T} [FiniteDimensional ℂ (Fixed W)]
    (F : Frame W)

lemma coordinate (i : Size W) (w : Word) :
    F.c i * F.number i w = ⟪F.e i,projectedWord W w⟫_ℂ := by
  have he := F.L_projection i (vec (kinBase W) w)
  change F.L i (projectedWord W w) = F.number i w • F.L i T.vacuum at he
  rw [F.L_vacuum,L,smul_apply,F.on_fixed,smul_smul] at he
  have hh : (F.c i)⁻¹ * ⟪F.e i,projectedWord W w⟫_ℂ = F.number i w :=
    smul_left_injective ℂ (show (F.e i:T.H) ≠ 0 from fun hz =>
      F.e.orthonormal.ne_zero i (Subtype.ext hz)) he
  rw [← hh,mul_inv_cancel_left₀ (F.nonzero i)]

lemma mixture (w : Word) :
    vacuumNumber (kinBase W) w = ∑ i, (F.weight i:ℂ) * F.number i w := by
  have he (i : Size W) : (F.weight i:ℂ) * F.number i w =
      ⟪omega W,F.e i⟫_ℂ * ⟪F.e i,projectedWord W w⟫_ℂ := by
    rw [weight,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm (F.c i),
      mul_assoc,F.coordinate,c,inner_conj_symm]
  simp_rw [he]
  rw [F.e.sum_inner_mul_inner,projectedWord,project,(translations W).inner_P]
  rfl

theorem distinct : Function.Injective F.number := by
  intro i j he
  let M := LinearMap.ker (F.c j • (innerSL ℂ (F.e i)).toLinearMap -
    F.c i • (innerSL ℂ (F.e j)).toLinearMap)
  have hm : M = ⊤ := by
    apply fixed_span W M.closed_of_finiteDimensional
    intro w _
    change F.c j * ⟪F.e i,projectedWord W w⟫_ℂ - F.c i * ⟪F.e j,projectedWord W w⟫_ℂ = 0
    rw [← F.coordinate,← F.coordinate,he,mul_left_comm,sub_self]
  by_contra h
  have hx : F.c j * ⟪F.e i,F.e i⟫_ℂ - F.c i * ⟪F.e j,F.e i⟫_ℂ = 0 :=
    (show F.e i ∈ M by rw [hm]; trivial)
  rw [F.e.orthonormal.inner_eq_zero (Ne.symm h),mul_zero,sub_zero] at hx
  exact (mul_ne_zero (F.nonzero j) (fun hz => F.e.orthonormal.ne_zero i (inner_self_eq_zero.mp hz))) hx

end ChargeLimit.Vacua.Frame
