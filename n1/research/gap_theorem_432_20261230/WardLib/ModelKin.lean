import WardDag.Model

/-! Sign and spin conventions of `Model`: momenta, the mixed relation, the spin matrices. From review E. -/

open GoT Matrix Complex

open scoped InnerProductSpace ComplexConjugate

namespace GoT.WardLib.ModelKin

/-- `trans` and `lowMomentum`: upstream's wave at the lower momentum is ours at the upper one. -/
theorem wave (x p : E4) : XuGap.translationWave (XuGap.splitPosition x) (GoT.Ward.lowMomentum p) =
    cexp (I * ((x 0 * p 0 - ∑ k : Fin 3, x k.succ * p k.succ : ℝ) : ℂ)) := by
  simp only [XuGap.translationWave, XuGap.timePhase, GoT.Ward.lowMomentum, XuGap.splitPosition, inner_neg_right,
    PiLp.inner_apply]
  congr 1
  simp [Fin.sum_univ_three]
  ring

/-- the symbol of upstream's `P_j` is the lower component -/
theorem comp (p : E4) (j : Fin 4) : XuGap.component j (GoT.Ward.lowMomentum p) = if j = 0 then p 0 else -p j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [XuGap.component_zero, GoT.Ward.lowMomentum, XuGap.splitPosition]
  · simp [XuGap.component_succ, GoT.Ward.lowMomentum, XuGap.splitPosition, Fin.succ_ne_zero]

/-- `dual` with `matrix A = conj A`: `Mlow(k') = (A⁻¹)ᴴ Mlow(k) A⁻¹` is preserved by `(conj A u, A z)`.
`spinSymbol k u z = uᵀ (k₀ + k·σ) z`. -/
theorem spin (k : E4) (u z : XuGap.WeylPair) : XuGap.spinSymbol k u z = u ⬝ᵥ (mink k *ᵥ z) := by
  simp [XuGap.spinSymbol, mink, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.add_apply]
  ring

theorem dual (A : SL2) (k k' : E4) (h : A.1ᴴ * mink k' * A.1 = mink k) (u z : XuGap.WeylPair) :
    XuGap.spinSymbol k' ((A.1.map conj) *ᵥ u) (A.1 *ᵥ z) = XuGap.spinSymbol k u z := by
  rw [spin, spin, ← h]
  have : (A.1.map conj) = (A.1ᴴ)ᵀ := by ext i j; simp [Matrix.conjTranspose]
  rw [this, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- `dottedMap (conj A) = A`. -/
theorem dotted (A : SL2) (M : Module.End ℂ XuGap.WeylPair) (h : ∀ u, M u = (A.1.map conj) *ᵥ u) (z) :
    XuGap.dottedMap M z = A.1 *ᵥ z := by
  change conj (M (conj z)) = _
  rw [h]; ext i
  simp only [Pi.conj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    map_add, map_mul, starRingEnd_self_apply]

end GoT.WardLib.ModelKin
