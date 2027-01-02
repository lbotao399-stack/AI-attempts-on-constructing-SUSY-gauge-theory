import ActualOldNativeSelectedGramBindingUnified432
/-! Exact square expansion of the actual selected affine row bank,
including original frozen offsets and inactive identity rows.
Inactive physical angle coordinates are zero, not integrated. -/
namespace Step17Source.Occupied.Marked
open XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]
def actualOldNativeSelectedAffineVector432(w:Windows I G)(A:Rows G R)(a:G→ℝ):R→ℝ:=
  fun r=>A.f r+∑x:G,w.coeff A r x*a x
def actualOldNativeSelectedAffineEnergy432(w:Windows I G)(A:Rows G R)(a:G→ℝ):ℝ:=
  (∑r:R,(actualOldNativeSelectedAffineVector432 w A a r)^2)/2
theorem actualOldNativeSelectedAffineVectorUnmasked432(w:Windows I G)(A:Rows G R)(a:G→ℝ)
    (ha:∀x:G,x∉w.active→a x=0)(r:R):
    actualOldNativeSelectedAffineVector432 w A a r=A.f r+∑x:G,A.L r x*a x:=by
  unfold actualOldNativeSelectedAffineVector432
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx:x∈w.active
  · simp [Windows.coeff,hx]
  · simp [Windows.coeff,hx,ha x hx]
theorem actualOldNativeSelectedAffineEnergyExpansion432(w:Windows I G)(A:Rows G R)(a:G→ℝ)
    (ha:∀x:G,x∉w.active→a x=0):
    actualOldNativeSelectedAffineEnergy432 w A a=
      (∑r:R,(A.f r)^2)/2+
      (fullSelectedSource w A)⬝ᵥa+
      (a⬝ᵥ(fullSelectedGram w A)*ᵥa)/2:=by
  classical
  let L:Matrix R G ℝ:=fun r x=>w.coeff A r x
  let f:=A.f
  let D:Matrix G G ℝ:=diagonal fun x=>if x∉w.active then 1 else 0
  have hV:actualOldNativeSelectedAffineVector432 w A a=f+L*ᵥa:=rfl
  have hj:fullSelectedSource w A=Lᵀ*ᵥf:=rfl
  have hG:fullSelectedGram w A=Lᵀ*L+D:=by
    ext x y
    unfold fullSelectedGram L D
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
    congr 1
    by_cases h:x=y
    · subst y
      simp
    · simp [Matrix.diagonal_apply,h]
  have hD:D*ᵥa=0:=by
    funext x
    unfold D
    rw [Matrix.mulVec_diagonal]
    by_cases hx:x∈w.active
    · simp [hx]
    · simp [hx,ha x hx]
  have hQ:fullSelectedGram w A*ᵥa=Lᵀ*ᵥ(L*ᵥa):=by
    rw [hG,Matrix.add_mulVec,hD,add_zero,Matrix.mulVec_mulVec]
  have hq:a⬝ᵥ(fullSelectedGram w A)*ᵥa=(L*ᵥa)⬝ᵥ(L*ᵥa):=by
    rw [hQ,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,Matrix.transpose_transpose]
  have hlin:(fullSelectedSource w A)⬝ᵥa=f⬝ᵥ(L*ᵥa):=by
    rw [hj,dotProduct_comm,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,Matrix.transpose_transpose,dotProduct_comm]
  rw [hlin,hq]
  unfold actualOldNativeSelectedAffineEnergy432
  rw [hV]
  simp only [pow_two]
  change ((f+L*ᵥa)⬝ᵥ(f+L*ᵥa))/2=(f⬝ᵥf)/2+f⬝ᵥ(L*ᵥa)+((L*ᵥa)⬝ᵥ(L*ᵥa))/2
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (L*ᵥa) f]
  ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedAffineEnergyExpansion432

#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedAffineVectorUnmasked432
