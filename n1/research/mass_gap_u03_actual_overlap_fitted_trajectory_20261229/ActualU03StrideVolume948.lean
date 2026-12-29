import XuGap.ActualU03VolumeInduction948

/-! Original adjoint overlap vacuum Eq.(5),(7): first k boxes
and exact period stride k, shared depth increased by one. -/
noncomputable section
namespace XuGap.ActualU03StrideVolume948
open Set

theorem stride_period_lower (D:ℕ→ℕ→ℝ→ℝ) (V:ℕ→ℝ) (k:ℕ) (S θ M η A:ℝ)
    (hk:0<k) (hS:0<S) (hV:∀ i,0<V i) (hVol:∀ i,V (i+k)=S*V i)
    (hMargin:θ*(M+A)>M+η+A/S)
    (h0:∀ i,Nat.lt i k→∀ N,∃ y∈Icc (-(1/8):ℝ) (1/8),Real.exp (-A*V i)≤|D i N y|)
    (hTransfer:∀ i N y,y∈Icc (-(1/8):ℝ) (1/8)→
      ∃ t∈Icc (-(1/4):ℝ) (1/4),Real.exp (-η*V (i+k))*|D i (N+1) y|≤|D (i+k) N t|)
    (hAnalytic:∀ i N,(∀ y∈Icc (-(1/8):ℝ) (1/8),|D i N y|<Real.exp (-A*V i))→
      ∀ t∈Icc (-(1/4):ℝ) (1/4),|D i N t|≤Real.exp ((M-θ*(M+A))*V i)) :
    ∀ i N,∃ y∈Icc (-(1/8):ℝ) (1/8),Real.exp (-A*V i)≤|D i N y| := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih=>
    intro N
    by_cases hb:i<k
    · exact h0 i hb N
    · have hk' : k ≤ i := Nat.le_of_not_gt hb
      let j:=i-k
      have hj : j < i := Nat.sub_lt (by omega) hk
      have he:j+k=i := Nat.sub_add_cancel hk'
      obtain ⟨y,hy,hyl⟩:=ih j hj (N+1)
      obtain ⟨t,ht,hTl⟩:=hTransfer j N y hy
      rw [he] at hTl
      by_contra hn
      push_neg at hn
      have hAupper:=hAnalytic i N hn t ht
      have hVi:V i=S*V j:=by rw [←he]; exact hVol j
      have hLower : Real.exp (-(η+A/S)*V i)≤|D i N t| := by
        have ex:-(η+A/S)*V i=-η*V i+(-A*V j) := by rw [hVi]; field_simp [hS.ne']; ring
        rw [ex,Real.exp_add]
        exact (mul_le_mul_of_nonneg_left hyl (Real.exp_nonneg _)).trans hTl
      have hExp:=Real.exp_le_exp.mp (hLower.trans hAupper)
      nlinarith [mul_pos (sub_pos.mpr hMargin) (hV i)]

end XuGap.ActualU03StrideVolume948
end
#print axioms XuGap.ActualU03StrideVolume948.stride_period_lower
