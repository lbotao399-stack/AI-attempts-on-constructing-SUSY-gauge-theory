import XuGap.ActualDiagonalIdentity
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H) (e:ℕ→ℝ) (hp:∀ n,0<e n)
variable {S e}
theorem actualRawEq13_add_smul (F G:ℕ→Module.End ℂ S.resolution.smooth)
    (d q:ℕ) (hF:ActualRawEq13 S e F d) (hG:ActualRawEq13 S e G q) (z:ℂ):
    ActualRawEq13 S e (fun i=>F i+z • G i) (max d q) :=by
  intro N
  obtain ⟨A,hA,h1⟩:=hF N
  obtain ⟨B,hB,h2⟩:=hG N
  refine ⟨A+‖z‖*B,by positivity,fun i j k v=>?_⟩
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul,map_add,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have hD: (1+(j:ℝ)+k)^d≤(1+(j:ℝ)+k)^(max d q):=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]) (le_max_left _ _)
  have hQ: (1+(j:ℝ)+k)^q≤(1+(j:ℝ)+k)^(max d q):=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]) (le_max_right _ _)
  have h1':‖actualEnergyWindow S (e i) j (F i (actualRawWindowCore S (e i) k v))‖≤
    A*(1+(j:ℝ)+k)^(max d q)/(1+|(j:ℝ)-k|)^N*‖v‖:=
      (h1 i j k v).trans (by gcongr)
  have h2':‖actualEnergyWindow S (e i) j (G i (actualRawWindowCore S (e i) k v))‖≤
    B*(1+(j:ℝ)+k)^(max d q)/(1+|(j:ℝ)-k|)^N*‖v‖:=
      (h2 i j k v).trans (by gcongr)
  exact (add_le_add h1' (mul_le_mul_of_nonneg_left h2' (norm_nonneg _))).trans_eq (by ring_nf)

def ActualDiagonalOp.addSmul (A B:ActualDiagonalOp S e) (z:ℂ):ActualDiagonalOp S e where
  F:=fun i=>A.F i+z • B.F i
  degree:=max A.degree B.degree
  raw:=actualRawEq13_add_smul A.F B.F _ _ A.raw B.raw z
  cut:=by
    intro n E hE x
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul,map_add,map_smul,A.cut n E hE,B.cut n E hE]

theorem ActualDiagonalOp.native_addSmul (A B:ActualDiagonalOp S e) (z:ℂ) (U:Ultrafilter ℕ):
    (A.addSmul B z).native hp U=A.native hp U+z • B.native hp U :=by
  have h:=ActualDiagonalOp.quadratic hp U A (actualDiagonalOne S e hp) B
    (actualDiagonalOne S e hp) (A.addSmul B z) z 1 (fun i=>by simp [actualDiagonalOne,ActualDiagonalOp.addSmul])
  rw [actualDiagonalOne_native S e hp U,mul_one,mul_one,one_smul] at h
  exact h.symm

#print axioms XuGap.ActualUltraPreHilbert.actualRawEq13_add_smul
#print axioms XuGap.ActualUltraPreHilbert.ActualDiagonalOp.native_addSmul
end ActualUltraPreHilbert
end XuGap
