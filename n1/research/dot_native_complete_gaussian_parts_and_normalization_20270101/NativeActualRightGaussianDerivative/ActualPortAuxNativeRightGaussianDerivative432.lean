import ActualPortAuxNativeRightGaussian432
/-! Original right-contraction derivation copied with the exact native
basis and finite word nilpotence. The signed slope uses M(q,p)-M(p,q). -/
namespace Paper
open YM YM.CF Matrix Module CliffordAlgebra Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n]
/-- Elements past which the derivative moves without a sign. -/
def ActualPortAuxPasses432 (p : n) (H : actualPortGrass432 n) : Prop := ∀ O : actualPortGrass432 n, actualPortAuxDeriv432 p (O*H)=O*actualPortAuxDeriv432 p H+actualPortAuxDeriv432 p O*H
lemma ActualPortAuxPasses432.one (p : n) : ActualPortAuxPasses432 p (1 : actualPortGrass432 n) := fun O => by simp [actualPortAuxDerivOne432]
lemma ActualPortAuxPasses432.add {p : n} {H K : actualPortGrass432 n} (h : ActualPortAuxPasses432 p H) (k : ActualPortAuxPasses432 p K) : ActualPortAuxPasses432 p (H+K) := fun O => by
  rw [mul_add,map_add,h,k,map_add]; noncomm_ring
lemma ActualPortAuxPasses432.smul {p : n} {H : actualPortGrass432 n} (h : ActualPortAuxPasses432 p H) (c : ℂ) : ActualPortAuxPasses432 p (c • H) := fun O => by
  rw [mul_smul_comm,map_smul,h,map_smul,smul_add,mul_smul_comm,mul_smul_comm]
lemma ActualPortAuxPasses432.sum {ι : Type*} (s : Finset ι) {p : n} {H : ι → actualPortGrass432 n} (h : ∀ i, ActualPortAuxPasses432 p (H i)) : ActualPortAuxPasses432 p (∑ i ∈ s, H i) := fun O => by
  rw [Finset.mul_sum,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i O
lemma ActualPortAuxPasses432.mul {p : n} {H K : actualPortGrass432 n} (h : ActualPortAuxPasses432 p H) (k : ActualPortAuxPasses432 p K) : ActualPortAuxPasses432 p (H*K) := fun O => by
  rw [← mul_assoc,k,h,k]; noncomm_ring
lemma ActualPortAuxPasses432.pow {p : n} {H : actualPortGrass432 n} (h : ActualPortAuxPasses432 p H) : ∀ k : ℕ, ActualPortAuxPasses432 p (H^k)
  | 0 => by simpa using ActualPortAuxPasses432.one p
  | k+1 => by rw [pow_succ]; exact (h.pow k).mul h
lemma actualPortAuxPassesPair432 (p q r : n) : ActualPortAuxPasses432 p (actualPortGrassGen432 q*actualPortGrassGen432 r : actualPortGrass432 n) := fun O => by
  rw [← mul_assoc,actualPortAuxDerivGen432,actualPortAuxDerivGen432,actualPortAuxDerivGen432]
  have e : actualPortAuxDeriv432 p (actualPortGrassGen432 q : actualPortGrass432 n)=if p=q then 1 else 0 := by
    have := actualPortAuxDerivGen432 p q (1 : actualPortGrass432 n); rwa [one_mul,actualPortAuxDerivOne432,zero_mul,sub_zero] at this
  rw [e]
  split_ifs <;> simp only [mul_zero,zero_mul,sub_zero,one_mul,zero_sub] <;> noncomm_ring
/-- The derivative of the quadratic actualPortGrassForm432. -/
def actualPortAuxSlopeNative432 (M : Matrix n n ℂ) (p : n) : actualPortGrass432 n := (1/2:ℂ) • ∑ q, (M q p-M p q) • actualPortGrassGen432 q
lemma actualPortAuxDerivForm432 (M : Matrix n n ℂ) (p : n) : actualPortAuxDeriv432 p (actualPortGrassForm432 M)=actualPortAuxSlopeNative432 M p := by
  have e : ∀ q r : n, actualPortAuxDeriv432 p (actualPortGrassGen432 q*actualPortGrassGen432 r : actualPortGrass432 n)=(if p=r then actualPortGrassGen432 q else 0)-(if p=q then actualPortGrassGen432 r else 0) := fun q r => by
    have := actualPortAuxDerivGen432 p q (1 : actualPortGrass432 n); rw [one_mul,actualPortAuxDerivOne432,zero_mul,sub_zero] at this
    rw [actualPortAuxDerivGen432,this]; split_ifs <;> simp
  unfold actualPortGrassForm432 actualPortAuxSlopeNative432
  rw [map_smul,map_sum]; congr 1
  simp only [map_sum,map_smul,e,smul_sub,Finset.sum_sub_distrib,sub_smul,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  congr 1
  rw [Finset.sum_comm]; simp
lemma actualPortAuxPassesForm432 (M : Matrix n n ℂ) (p : n) : ActualPortAuxPasses432 p (actualPortGrassForm432 M) := by
  unfold actualPortGrassForm432; exact (ActualPortAuxPasses432.sum _ fun q => ActualPortAuxPasses432.sum _ fun r => (actualPortAuxPassesPair432 p q r).smul _).smul _
lemma actualPortAuxPassesGaussian432 (M : Matrix n n ℂ) (p : n) : ActualPortAuxPasses432 p (actualPortGrassGaussian432 M) := by
  unfold actualPortGrassGaussian432; exact ActualPortAuxPasses432.sum _ fun k => ((actualPortAuxPassesForm432 M p).pow k).smul _
lemma actualPortAuxDerivPower432 (M : Matrix n n ℂ) (p : n) : ∀ k : ℕ, actualPortAuxDeriv432 p (actualPortGrassForm432 M^(k+1))=((k+1:ℕ):ℂ) • (actualPortGrassForm432 M^k*actualPortAuxSlopeNative432 M p)
  | 0 => by simp [actualPortAuxDerivForm432]
  | k+1 => by
    have c := fun O => (actualPortGrassFormCommute432 M O).symm.eq
    rw [pow_succ,actualPortAuxPassesForm432 M p,actualPortAuxDerivPower432 M p k,actualPortAuxDerivForm432,smul_mul_assoc,mul_assoc,c,← mul_assoc,← pow_succ]
    nth_rw 1 [← one_smul ℂ (actualPortGrassForm432 M^(k+1)*actualPortAuxSlopeNative432 M p)]
    rw [← add_smul]; congr 1; push_cast; ring
theorem actualPortAuxDerivGaussian432 (M : Matrix n n ℂ) (p : n) : actualPortAuxDeriv432 p (actualPortGrassGaussian432 M)=actualPortGrassGaussian432 M*actualPortAuxSlopeNative432 M p := by
  have z : actualPortGrassForm432 M^Fintype.card n*actualPortAuxSlopeNative432 M p=0 := by
    have a := actualPortAuxDerivPower432 M p (Fintype.card n)
    rw [actualPortAuxFormPowerZero432 M,map_zero] at a
    exact (smul_eq_zero.mp a.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (Fintype.card n)))
  unfold actualPortGrassGaussian432
  have l : (∑ k ∈ Finset.range (Fintype.card n+1), (k.factorial:ℂ)⁻¹ • actualPortGrassForm432 M^k)*actualPortAuxSlopeNative432 M p=
      ∑ k ∈ Finset.range (Fintype.card n), ((k.factorial:ℂ)⁻¹ • actualPortGrassForm432 M^k)*actualPortAuxSlopeNative432 M p := by
    rw [Finset.sum_range_succ,add_mul,smul_mul_assoc _ (actualPortGrassForm432 M^Fintype.card n),z,smul_zero,add_zero,Finset.sum_mul]
  rw [l,Finset.sum_range_succ',map_add,map_sum]
  have o : actualPortAuxDeriv432 p ((Nat.factorial 0:ℂ)⁻¹ • actualPortGrassForm432 M^0)=0 := by simp [actualPortAuxDerivOne432]
  rw [o,add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,actualPortAuxDerivPower432,smul_smul,smul_mul_assoc]; congr 1
  rw [Nat.factorial_succ]; push_cast
  have : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [mul_inv,mul_comm ((k:ℂ)+1)⁻¹,mul_assoc,inv_mul_cancel₀ this,mul_one]
end
end Paper
#print axioms Paper.actualPortAuxDerivForm432
#print axioms Paper.actualPortAuxPassesGaussian432
#print axioms Paper.actualPortAuxDerivGaussian432
