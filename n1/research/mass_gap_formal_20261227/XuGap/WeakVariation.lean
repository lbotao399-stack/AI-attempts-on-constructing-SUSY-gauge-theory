import XuGap.AxisMotion

/-!
# Differentiation between two smooth vectors

Move both translation factors off the bounded operator. This avoids
differentiability assumptions on its range prior to regularization.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

omit [CompleteSpace H] in
theorem JointSpectrum.transport_inner (S : JointSpectrum H) (x : Momentum) (A : H →L[ℂ] H)
    (u v : H) : ⟪u,S.transport x A v⟫_ℂ = ⟪S.move (-x) u,A (S.move (-x) v)⟫_ℂ := by
  rw [S.move_inner,neg_neg]
  rfl

theorem ContinuumSector.back_slope (j : Fin 4) (v : S.resolution.smooth) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => S.move (-((s*r) • axis j)) v)
      ((-↑r * Complex.I) • S.move (-((t*r) • axis j)) (X.fields.susy.P j v)) t := by
  have h := (X.move_slope j v (-(t*r))).scomp t (((hasDerivAt_id' t).mul_const r).neg)
  simp only [Function.comp_def,one_mul,neg_smul,← Complex.coe_smul,Complex.ofReal_neg,
    smul_smul] at h
  rw [neg_mul,neg_smul]
  exact h

theorem ContinuumSector.weak_slope (j : Fin 4) (A : H →L[ℂ] H)
    (u v : S.resolution.smooth) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪(u:H),S.transport ((s*r) • axis j) A v⟫_ℂ)
      ((↑r * Complex.I) * (⟪(X.fields.susy.P j u : H),S.transport ((t*r) • axis j) A v⟫_ℂ -
        ⟪(u:H),S.transport ((t*r) • axis j) A (X.fields.susy.P j v)⟫_ℂ)) t := by
  have h := (X.back_slope j u r t).inner ℂ
    ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (X.back_slope j v r t))
  simp only [S.transport_inner]
  simp only [ContinuousLinearMap.coe_restrictScalars',Function.comp_def,map_smul,
    inner_smul_left,inner_smul_right,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I] at h
  convert h using 1
  ring

theorem ContinuumSector.symmetric (j : Fin 4) : (X.fields.susy.P j).IsSymmetric := by
  intro u v
  have h := X.weak_slope j 1 u v 1 0
  simp only [S.transport_unit, ContinuousLinearMap.one_apply,Complex.ofReal_one,one_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h.unique (hasDerivAt_const (0 : ℝ)
    ⟪(u:H),(v:H)⟫_ℂ))).resolve_left Complex.I_ne_zero)

theorem ContinuumSector.weak_diff (j : Fin 4) (A : H →L[ℂ] H)
    (a : Module.End ℂ S.resolution.smooth)
    (ha : ∀ v : S.resolution.smooth, A v = a v) (u v : S.resolution.smooth) :
    HasDerivAt (fun s : ℝ => ⟪(u:H),S.transport (s • axis j) A v⟫_ℂ)
      (Complex.I * ⟪(u:H),(oddDiff (X.fields.susy.P j) a v : H)⟫_ℂ) 0 := by
  have h := X.weak_slope j A u v 1 0
  simp only [mul_one,zero_smul,S.transport_zero,Complex.ofReal_one,one_mul,ha] at h
  change HasDerivAt _ (Complex.I * ⟪(u:H),
    (X.fields.susy.P j (a v):H) - (a (X.fields.susy.P j v) : H)⟫_ℂ) _
  rw [inner_sub_right,← show ⟪(X.fields.susy.P j u : H),(a v : H)⟫_ℂ =
      ⟪(u:H),(X.fields.susy.P j (a v):H)⟫_ℂ from X.symmetric j u (a v)]
  exact h

#print axioms XuGap.JointSpectrum.transport_inner
#print axioms XuGap.ContinuumSector.back_slope
#print axioms XuGap.ContinuumSector.weak_slope
#print axioms XuGap.ContinuumSector.symmetric
#print axioms XuGap.ContinuumSector.weak_diff

end XuGap
