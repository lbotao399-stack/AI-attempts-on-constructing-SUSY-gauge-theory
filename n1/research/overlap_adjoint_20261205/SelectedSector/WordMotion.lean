import SelectedSector.FirstRead

/-! The four weak diagonal readings determine the actual strong
derivatives on the word image. No momentum action, vector derivative
or mixed derivative is supplied separately. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] {S : JointSpectrum H}
variable {D : Variations S V} (h : Directions D)

omit [CompleteSpace H] in
theorem weak_axis {x y u : H} {j : Fin 4}
    (he : HasDerivAt (fun t : ℝ => S.U (t • coordinateAxis j) x) (Complex.I • y) 0) :
    HasDerivAt (fun t : ℝ => ⟪u,S.U (t • coordinateAxis j) x⟫_ℂ)
      (Complex.I * ⟪u,y⟫_ℂ) 0 := by
  have hu := ((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 he
  rw [←inner_smul_right]
  exact hu

omit [CompleteSpace H] in
theorem Variations.ext {v w : S.resolution.smooth}
    (h : ∀ u, ⟪D.read u,v⟫_ℂ = ⟪D.read u,w⟫_ℂ) : v = w := by
  have ha (x : H) : ⟪x,(v:H)⟫_ℂ = ⟪x,(w:H)⟫_ℂ :=
    D.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) h
  exact Subtype.ext (ext_inner_left ℂ ha)

include h in
theorem Directions.axis (j : Fin 4) (v : V) :
    (actualRNMomentumRegister S j).act (D.read v) =
      if j = 0 then D.read (D.p j v) else -D.read (D.p j v) := by
  let Y := (actualRNMomentumRegister S j).act
  let Z : V →ₗ[ℂ] S.resolution.smooth :=
    if j = 0 then D.read.comp (D.p j) else -(D.read.comp (D.p j))
  have hz (u : V) : Z u = if j = 0 then D.read (D.p j u) else -D.read (D.p j u) := by
    unfold Z
    split <;> rfl
  have hm (u : V) : ⟪D.read u,Y (D.read u)⟫_ℂ = ⟪D.read u,Z u⟫_ℂ := by
    have hd := (weak_axis (u:=(D.read u:H))
      ((actualRNMomentumRegister_generator S j).derivative (D.read u))).unique (h j u)
    have he := mul_left_cancel₀ Complex.I_ne_zero hd
    rw [hz,←show (actualRNMomentumRegister S j).act = Y from rfl]
    rw [D.moment_pair] at he
    split <;> rename_i hj
    · rw [if_pos hj] at he
      exact he
    rw [if_neg hj] at he
    rw [inner_neg_right]
    exact he
  rw [←hz]
  exact Variations.ext (D:=D) (fun u => polar_diagonal D.read (Y.comp D.read) D.read Z hm u v)

include h in
theorem Directions.strong (j : Fin 4) (v : V) :
    HasDerivAt (fun t : ℝ => S.U (t • coordinateAxis j) (D.read v))
      (Complex.I • (if j = 0 then (D.read (D.p j v):H) else -(D.read (D.p j v):H))) 0 := by
  have he := (actualRNMomentumRegister_generator S j).derivative (D.read v)
  rw [h.axis] at he
  split_ifs at he ⊢ <;> exact he

#print axioms XuGap.SelectedSector.weak_axis
#print axioms XuGap.SelectedSector.Variations.ext
#print axioms XuGap.SelectedSector.Directions.axis
#print axioms XuGap.SelectedSector.Directions.strong
end XuGap.SelectedSector
