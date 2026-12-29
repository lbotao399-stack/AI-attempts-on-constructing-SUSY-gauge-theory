import XuGap.OriginalPWindVariable944

/-! Original periodic functional §2–3: whole insertion differences at fixed
birth. Same A norms, P arrays, actual variable amplification. -/
namespace XuGap
open scoped BigOperators
noncomputable section

theorem originalPMarkedDifferenceNormalize944 (D K B e:ℝ) (D' K':ℝ)
    (hK:0<K) (hK':0<K') (hB:0≤B)
    (hD':0≤D') (he:0≤e)
    (hrel:K'≤B*K)
    (hstep:D≤B*(D'+e*K')):
    D/K≤B^2*(D'/K'+e):=by
  apply (div_le_iff₀ hK).mpr
  have h₁:0≤D'/K'+e:=add_nonneg (div_nonneg hD' hK'.le) he
  have h₂:=mul_le_mul_of_nonneg_right hrel h₁
  have hh:=mul_le_mul_of_nonneg_left h₂ hB
  have hd:K'*(D'/K'+e)=D'+e*K':=by
    field_simp
  rw [hd] at hh
  refine hstep.trans ?_
  convert hh using 1
  ring

theorem originalPMarkedBackward944 (D B e:ℕ→ℝ) (m:ℕ)
    (hB:∀ j,0≤B j)
    (hstep:∀ j<m,D j≤B j*(D (j+1)+e j))
    (hbirth:D m≤0):
    D 0≤∑ j∈Finset.range m,(∏ i∈Finset.range (j+1),B i)*e j:=by
  induction m generalizing D B e with
  |zero=>simpa using hbirth
  |succ m ih=>
    have ht:=ih (fun j=>D (j+1)) (fun j=>B (j+1)) (fun j=>e (j+1))
      (fun j=>hB _) (fun j hj=>hstep (j+1) (by omega)) (by simpa [Nat.add_comm] using hbirth)
    have h0:=hstep 0 (by omega)
    refine h0.trans ((mul_le_mul_of_nonneg_left (add_le_add_right ht (e 0)) (hB 0)).trans ?_)
    rw [Finset.sum_range_succ',mul_add,Finset.mul_sum]
    simp only [Finset.prod_range_succ', Finset.prod_range_zero, one_mul]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i _
    exact le_of_eq (by ring)

theorem originalPWholeMarkedWinding944 (D K B T:ℕ→ℝ) (m:ℕ)
    (hD:∀ j,0≤D j) (hK:∀ j,0<K j)
    (hB:∀ j,0≤B j) (hT:∀ j,0≤T j)
    (c q:ℝ) (hc:0≤c) (hq:2≤q)
    (hg:∀ j,q*T j≤T (j+1))
    (hamp:∀ j,B j^2≤Real.exp (c*T j/8))
    (hsmall:Real.exp (-2*(3*c*T 0/8)*(q-1))≤1/2)
    (hrel:∀ j<m,K (j+1)≤B j*K j)
    (hstep:∀ j<m,D j≤B j*(D (j+1)+Real.exp (-c*T j)*K (j+1)))
    (hbirth:D m≤0):
    D 0≤2*K 0*Real.exp (-3*c*T 0/4):=by
  have hn:=originalPMarkedBackward944 (fun j=>D j/K j) (fun j=>B j^2)
    (fun j=>Real.exp (-c*T j)) m (fun j=>sq_nonneg (B j))
    (fun j hj=>originalPMarkedDifferenceNormalize944 (D j) (K j) (B j)
      (Real.exp (-c*T j)) (D (j+1)) (K (j+1)) (hK j) (hK _) (hB j)
      (hD _) (Real.exp_nonneg _) (hrel j hj) (hstep j hj))
    (div_nonpos_of_nonpos_of_nonneg hbirth (hK m).le)
  have hw:=originalPWindVariable944 T (fun j=>B j^2) hT
    (fun j=>sq_nonneg _) c q hc hq hg hamp hsmall m
  have hh: D 0/K 0≤2*Real.exp (-3*c*T 0/4):=hn.trans hw
  have he: D 0≤(2*Real.exp (-3*c*T 0/4))*K 0:=(div_le_iff₀ (hK 0)).mp hh
  convert he using 1;ring

#print axioms originalPWholeMarkedWinding944
#print axioms originalPMarkedDifferenceNormalize944
#print axioms originalPMarkedBackward944
end
end XuGap
