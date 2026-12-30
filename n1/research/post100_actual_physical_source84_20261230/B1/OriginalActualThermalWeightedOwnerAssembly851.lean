import OriginalActualThermalGlobalOwnerContraction851
import OriginalActualThermalWeightedInnovation851

/-! Literal weighted local innovation and unique physical outgoing
owner assembly. The padded A columns have the true diagonal Gram of
their assigned output mask. No independent local or global Q+MMᵀ
bound, and no independent assumed block-zero Q or M in this receiver.
Actual selected T/B, normalized padded A and physical owner/marker
roster remain inputs from the original complete chart. -/
namespace XuGap.ActualThermalWeightedOwnerAssembly851
open ActualThermalGlobalOwnerContraction851 ActualThermalWeightedInnovation851
open scoped Matrix BigOperators
noncomputable section
variable {I J O:Type} [Fintype I] [Fintype J] [Fintype O]
 [DecidableEq I] [DecidableEq J] [DecidableEq O]

def outputWeight (outOwner:J→Option O)(o:O)(j:J):ℝ :=
  if outOwner j=some o then 1 else 0

omit [Fintype J] [Fintype O] [DecidableEq I] in
/-- Padded normalized physical output columns vanish exactly off the
assigned owner, as a consequence of their literal diagonal Gram. -/
theorem maskedGram_col_zero (outOwner:J→Option O)(o:O)(A:Matrix I J ℝ)
    (hA:A.transpose*A=Matrix.diagonal (outputWeight outOwner o))
    (j:J)(hj:outOwner j≠some o)(i:I):A i j=0:=by
  have h:=congrArg (fun D:Matrix J J ℝ=>D j j) hA
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply_eq,outputWeight,if_neg hj] at h
  have hh:A i j*A i j≤∑ k,A k j*A k j :=
    Finset.single_le_sum (fun k _=>mul_self_nonneg (A k j)) (Finset.mem_univ i)
  nlinarith only [h,hh]

omit [Fintype O] [DecidableEq I] in
theorem maskedGram_restrict (outOwner:J→Option O)(o:O)(A:Matrix I J ℝ)
    (hA:A.transpose*A=Matrix.diagonal (outputWeight outOwner o)):
    A*Matrix.diagonal (outputWeight outOwner o)=A:=by
  ext i j
  rw [Matrix.mul_diagonal]
  by_cases hj:outOwner j=some o
  · simp [outputWeight,hj]
  · simp [outputWeight,hj,maskedGram_col_zero outOwner o A hA j hj i]

omit [Fintype O] in
/-- Exact isometric-column contraction for the physical zero-padded
outgoing columns, including inactive columns. -/
theorem maskedAdjoint_contract (outOwner:J→Option O)(o:O)(A:Matrix I J ℝ)
    (hA:A.transpose*A=Matrix.diagonal (outputWeight outOwner o))(x:I→ℝ):
    sqn (A.transpose*ᵥx)≤sqn x:=by
  let P:=A*A.transpose
  have hs:P.transpose=P:=by simp [P]
  have hi:P*P=P:=by
    dsimp [P]
    calc
      _ = A*(A.transpose*A)*A.transpose := by simp [Matrix.mul_assoc]
      _ = A*A.transpose := by rw [hA,maskedGram_restrict outOwner o A hA]
  have h:sqn (A.transpose*ᵥx)=sqn (P*ᵥx):=by
    rw [projection_sq P hs hi]
    unfold sqn
    rw [dot_adj A.transpose (A.transpose*ᵥx) x,Matrix.transpose_transpose,
      Matrix.mulVec_mulVec,dot_symm]
  rw [h]
  exact projection_contract P hs hi x

/-- Physical coordinate projector for this actual owner, retaining only
the genuine marked W rows. -/
def ownerMarkerWeight (owner:I→O)(marker:I→Bool)(o:O)(i:I):ℝ:=
  if owner i=o ∧ marker i=true then 1 else 0
def ownerMarker (owner:I→O)(marker:I→Bool)(o:O):Matrix I I ℝ:=
  Matrix.diagonal (ownerMarkerWeight owner marker o)

omit [Fintype I] [Fintype O] in
theorem ownerMarker_symm (owner:I→O)(marker:I→Bool)(o:O):
    (ownerMarker owner marker o).transpose=ownerMarker owner marker o:=by simp [ownerMarker]

omit [Fintype O] in
theorem ownerMarker_idem (owner:I→O)(marker:I→Bool)(o:O):
    ownerMarker owner marker o*ownerMarker owner marker o=ownerMarker owner marker o:=by
  unfold ownerMarker
  rw [Matrix.diagonal_mul_diagonal]
  congr
  funext i
  by_cases h:owner i=o ∧ marker i=true <;> simp [ownerMarkerWeight,h]

variable {K:O→Type} [∀ o,Fintype (K o)] [∀ o,DecidableEq (K o)]

def actualOwnerQ (owner:I→O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ)(o:O):Matrix I I ℝ:=
  innovation (ownerMarker owner marker o) (weightedP (w o) (T o) (B o))

def actualOwnerM (owner:I→O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ)
    (A:O→Matrix I J ℝ)(o:O):Matrix I J ℝ:=
  effectiveMean (ownerMarker owner marker o) (weightedP (w o) (T o) (B o)) (w o) (A o)

def assembledQ (owner:I→O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ):Matrix I I ℝ:=
  fun i k=>actualOwnerQ owner marker w T B (owner i) i k
def assembledM (owner:I→O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ)
    (A:O→Matrix I J ℝ):Matrix I J ℝ:=
  fun i j=>actualOwnerM owner marker w T B A (owner i) i j

omit [Fintype O] [∀ o,DecidableEq (K o)] in
/-- True cross-owner innovation block zero from the coordinate marker
on the right, not an independent supplied block-zero property. -/
theorem assembledQ_block (owner:I→O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ):
    InputBlock owner (assembledQ owner marker w T B):=by
  intro i k hik
  unfold assembledQ actualOwnerQ innovation
  change ((ownerMarker owner marker (owner i)*weightedP (w (owner i)) (T (owner i)) (B (owner i)))*
    Matrix.diagonal (ownerMarkerWeight owner marker (owner i))) i k=0
  rw [Matrix.mul_diagonal]
  simp [ownerMarkerWeight,Ne.symm hik]

omit [Fintype J] [Fintype O] [∀ o,DecidableEq (K o)] in
/-- True outgoing cross-owner zeros derive from the actual assigned
padded Gram, not a second hM assumption. -/
theorem assembledM_block (owner:I→O)(outOwner:J→Option O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ)
    (A:O→Matrix I J ℝ)
    (hA:∀ o,(A o).transpose*A o=Matrix.diagonal (outputWeight outOwner o)):
    OutputBlock owner outOwner (assembledM owner marker w T B A):=by
  intro i j hj
  unfold assembledM actualOwnerM effectiveMean
  simp only [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [maskedGram_col_zero outOwner (owner i) (A (owner i)) (hA (owner i)) j hj k,mul_zero]

omit [Fintype O] [∀ o,DecidableEq (K o)] in
theorem quad_owner_exact (owner:I→O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ)
    (o:O)(x:I→ℝ):
    quad (assembledQ owner marker w T B) (ownerPart owner o x)=
      dprod (ownerPart owner o x) (actualOwnerQ owner marker w T B o*ᵥownerPart owner o x):=by
  unfold quad dprod
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi:owner i=o <;> simp [assembledQ,ownerPart,hi,mul_assoc]

omit [Fintype O] [DecidableEq J] [∀ o,DecidableEq (K o)] in
theorem out_owner_exact (owner:I→O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ)
    (A:O→Matrix I J ℝ)(o:O)(x:I→ℝ):
    outSq (assembledM owner marker w T B A) (ownerPart owner o x)=
      sqn ((actualOwnerM owner marker w T B A o).transpose*ᵥownerPart owner o x):=by
  unfold outSq sqn dprod
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,←pow_two]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:owner i=o <;> simp [assembledM,ownerPart,hi]

omit [Fintype O] in
/-- Direct genuine local physical weighted Q and padded A budget. -/
theorem actualOwner_contract (owner:I→O)(outOwner:J→Option O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ)
    (A:O→Matrix I J ℝ)
    (hw:∀ o i,0≤w o i ∧ w o i≤1)
    (hBs:∀ o,(B o).transpose=B o)
    (hB:∀ o,B o*((weightedZ (w o) (T o)).transpose*weightedZ (w o) (T o))=1)
    (hA:∀ o,(A o).transpose*A o=Matrix.diagonal (outputWeight outOwner o))
    (o:O)(x:I→ℝ):
    dprod x (actualOwnerQ owner marker w T B o*ᵥx)+
      sqn ((actualOwnerM owner marker w T B A o).transpose*ᵥx)≤sqn x:=by
  let G:=ownerMarker owner marker o
  let P:=weightedP (w o) (T o) (B o)
  have hGs:G.transpose=G:=ownerMarker_symm owner marker o
  have hGi:G*G=G:=ownerMarker_idem owner marker o
  have hPs:P.transpose=P:=weightedP_symm (w o) (T o) (B o) (hBs o)
  have hPi:P*P=P:=weightedP_idem (w o) (T o) (B o) (hB o)
  change dprod x (innovation G P*ᵥx)+sqn ((effectiveMean G P (w o) (A o)).transpose*ᵥx)≤sqn x
  have hQ:dprod x (innovation G P*ᵥx)=sqn (P*ᵥ(G*ᵥx)):=by
    unfold innovation
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,dot_adj G x,hGs,
      ←projection_sq P hPs hPi]
  have hM:sqn ((effectiveMean G P (w o) (A o)).transpose*ᵥx)≤sqn ((1-P)*ᵥ(G*ᵥx)):=by
    have hdiag:(Matrix.diagonal (w o)).transpose=Matrix.diagonal (w o):=by simp
    unfold effectiveMean
    simp only [Matrix.transpose_mul,hGs,complement_symm P hPs,hdiag]
    simp only [←Matrix.mulVec_mulVec]
    exact (maskedAdjoint_contract outOwner o (A o) (hA o) _).trans (weight_contract (w o) (hw o) _)
  rw [hQ]
  calc
    _ ≤ sqn (P*ᵥ(G*ᵥx))+sqn ((1-P)*ᵥ(G*ᵥx)):=add_le_add (le_refl _) hM
    _ = sqn (G*ᵥx):=projection_split P hPs hPi _
    _ ≤ sqn x:=projection_contract G hGs hGi x

/-- Full actual assembled row budget from the literal Gram, marker
coordinate projector, actual weights and unique physical outgoing
column mask. No additional local or global contraction premise. -/
theorem actual_weighted_owner_assembly (owner:I→O)(outOwner:J→Option O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ)
    (A:O→Matrix I J ℝ)
    (hw:∀ o i,0≤w o i ∧ w o i≤1)
    (hBs:∀ o,(B o).transpose=B o)
    (hB:∀ o,B o*((weightedZ (w o) (T o)).transpose*weightedZ (w o) (T o))=1)
    (hA:∀ o,(A o).transpose*A o=Matrix.diagonal (outputWeight outOwner o))
    (x:I→ℝ):
    quad (assembledQ owner marker w T B) x+outSq (assembledM owner marker w T B A) x≤sqNorm x:=by
  apply global_owner_contraction owner outOwner _ _
    (assembledQ_block owner marker w T B) (assembledM_block owner outOwner marker w T B A hA) _ x
  intro o v
  rw [quad_owner_exact,out_owner_exact]
  have hh:=actualOwner_contract owner outOwner marker w T B A hw hBs hB hA o (ownerPart owner o v)
  simpa [sqn,dprod,sqNorm,pow_two] using hh

end
end XuGap.ActualThermalWeightedOwnerAssembly851
#print axioms XuGap.ActualThermalWeightedOwnerAssembly851.maskedAdjoint_contract
#print axioms XuGap.ActualThermalWeightedOwnerAssembly851.assembledQ_block
#print axioms XuGap.ActualThermalWeightedOwnerAssembly851.assembledM_block
#print axioms XuGap.ActualThermalWeightedOwnerAssembly851.actualOwner_contract
#print axioms XuGap.ActualThermalWeightedOwnerAssembly851.actual_weighted_owner_assembly
