import ChargeLimit.AxialLine

/-! The projected odd words span at most one line. The argument
compares two orders of applying compact products to one nonzero odd
projection. It does not diagonalize any unbounded operator. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS
variable {T : QuantumTheory} (W : SectorBase T) {u v : Word}

theorem odd_parallel (hn : ‖T.vacuum‖ = 1) (hs : AxialSpan (vacuumNumber (kinBase W)))
    (hz : AxialZeros (vacuumNumber (kinBase W)))
    (cu : CompactWord u) (hu : OddProduct u) (h : projectedWord W u ≠ 0)
    (cv : CompactWord v) (hv : OddProduct v) :
    ∃ z : ℂ, projectedWord W v =
      z • project W (reverseProduct T u (vacuum (kinBase W))) := by
  let V := kinBase W
  let y := projectedWord W u
  obtain ⟨r,hD,hA⟩ := local_word T cu
  obtain ⟨s,hB,hE⟩ := local_word T cv
  have h₁ := (product_adj V u).symm
  have h₂ := product_adj V v
  have hy : (y:T.H) ∈ Accessible T := projected_accessible W (local_product T cu).1
  obtain ⟨c,hc⟩ := accessible_image W hy ⟨_,_,hA⟩ h₁
  obtain ⟨f,hf⟩ := accessible_image W hy ⟨_,_,hB⟩ h₂
  have hC := hc.odd_line W hn hs hz hu hu
  obtain ⟨_,w,hw,hl,he⟩ := hv.1.reverse T
  have hF : project W f = ⟪projectedWord W w,y⟫_ℂ • omega W :=
    Image.odd_line W hn hs hz hu ⟨hw,hl.symm ▸ hv.2⟩ (he ▸ hf)
  have h0 : ⟪y,y⟫_ℂ ≠ 0 := fun hh => h (inner_self_eq_zero.mp hh)
  refine ⟨(⟪y,y⟫_ℂ)⁻¹ * ⟪projectedWord W w,y⟫_ℂ,sub_eq_zero.mp (projected_test W ?_)⟩
  intro x hx
  have hx' : (projectedWord W x:T.H) ∈ Accessible T :=
    projected_accessible W (local_product T hx).1
  obtain ⟨d,hd⟩ := accessible_image W hx' ⟨_,_,hD⟩ h₁.symm
  obtain ⟨e,he'⟩ := accessible_image W hx' ⟨_,_,hE⟩ h₂.symm
  have ht := Image.compressed W (u:=projectedWord W x) (v:=y) hy hA h₁ hB h₂ hd he' hc hf
  rw [(hu.1.reverse T).1,Bool.false_and,show sign false = 1 from rfl,one_mul,
    hF,hC,inner_smul_right,inner_smul_right,hd.at_omega W,he'.at_omega W] at ht
  rw [inner_sub_right,inner_smul_right,sub_eq_zero,mul_assoc,ht]
  exact (inv_mul_cancel_left₀ h0 _).symm

end ChargeLimit.Vacua
