import ChargeLimit.AxialSpan
import ChargeLimit.AxialProducts

/-! Under axial density, the orthogonal complement within the invariant
space of the projected odd words consists of vacuum multiples. This
applies to partial images of odd projections under odd products. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS
variable {T : QuantumTheory} (W : SectorBase T) {c : T.H} {D : Op T}
    {u y : Word}

lemma Image.at_omega {v : Fixed W} (hc : Image D v c) :
    ⟪project W c,omega W⟫_ℂ = ⟪v,project W (D (vacuum (kinBase W)))⟫_ℂ := by
  unfold project
  rw [(translations W).P_inner,(translations W).inner_P]
  exact hc (vacuum (kinBase W))

lemma axial_line (hn : ‖T.vacuum‖ = 1) (hd : AxialSpan (vacuumNumber (kinBase W)))
    (hz : AxialZeros (vacuumNumber (kinBase W))) (x : Fixed W)
    (ho : ∀ w, CompactWord w → OddProduct w → ⟪x,projectedWord W w⟫_ℂ = 0) :
    x = ⟪omega W,x⟫_ℂ • omega W := by
  let v := x - ⟪omega W,x⟫_ℂ • omega W
  let M := (innerSL ℂ v).ker
  have hm : M = ⊤ := by
    apply axial_dense W hd (isClosed_eq (innerSL ℂ v).continuous continuous_const)
    · change ⟪v,omega W⟫_ℂ = 0
      have h₀ : ‖omega W‖ = 1 := hn
      dsimp only [v]
      rw [inner_sub_left,inner_smul_left,inner_self_eq_norm_sq_to_K,
        h₀,RCLike.ofReal_one,one_pow,mul_one,inner_conj_symm,sub_self]
    intro w hw h
    change ⟪v,projectedWord W w⟫_ℂ = 0
    have he : ⟪omega W,projectedWord W w⟫_ℂ = 0 := by
      unfold projectedWord project
      rw [(translations W).inner_P]
      exact hz w h
    simp only [v,inner_sub_left,inner_smul_left,ho w hw h,he,mul_zero,sub_zero]
  have hv : ⟪v,v⟫_ℂ = 0 := (show v ∈ M by rw [hm]; trivial)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hv)

theorem Image.odd_line (hn : ‖T.vacuum‖ = 1) (hd : AxialSpan (vacuumNumber (kinBase W)))
    (hz : AxialZeros (vacuumNumber (kinBase W))) (hy : OddProduct y) (hu : OddProduct u)
    (hc : Image (product T u) (projectedWord W y) c) :
    project W c = ⟪projectedWord W u,projectedWord W y⟫_ℂ • omega W := by
  have he : ⟪omega W,project W c⟫_ℂ = ⟪projectedWord W u,projectedWord W y⟫_ℂ := by
    simpa only [star_inner_eq,projectedWord,vec] using congrArg (star : ℂ → ℂ) (hc.at_omega W)
  exact (axial_line W hn hd hz _ (fun w _ hw => odd_image_zero W hz hy hu hw hc)).trans
    (congrArg (· • omega W) he)

theorem projected_test {x : Fixed W}
    (h : ∀ w, CompactWord w → ⟪projectedWord W w,x⟫_ℂ = 0) : x = 0 := by
  let M := (innerSL ℂ x).ker
  have hm : M = ⊤ := fixed_span W (isClosed_eq (innerSL ℂ x).continuous continuous_const)
    (fun w hw => inner_eq_zero_symm.mp (h w hw))
  exact inner_self_eq_zero.mp (show ⟪x,x⟫_ℂ = 0 from (show x ∈ M by rw [hm]; trivial))

end ChargeLimit.Vacua
