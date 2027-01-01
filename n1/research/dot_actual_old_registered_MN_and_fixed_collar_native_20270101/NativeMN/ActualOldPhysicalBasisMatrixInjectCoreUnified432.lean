import ActualOldPhysicalBasisMatrixKernelCoreUnified432
/-! Full actual original uncut physical M0ᵀM0+N0ᵀN0=I. The only
nonfinite prerequisites are the literal Fourier symbol receipts
and actual corrected metric/positive-root/complement identities
at true coarse mesh momenta. No arbitrary physical hGram. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C" => RegisteredFace M.val

/-- Physical Gram matrix entry is the measured complex inner product
of actual column actions. This finite identity uses no analytic
closure and no added gauge color normalization. -/
theorem actualOldPhysicalGramPair432{A B:Type}[Fintype A][Fintype B]
    (L:Matrix A B ℝ)(u z:B→ℂ):
    actualOldPhysicalInner432 (actualOldPhysicalComplexAction432 L u)
      (actualOldPhysicalComplexAction432 L z)=
      ∑i:B,∑j:B,star (u i)*((L.transpose*L) i j:ℂ)*z j:=by
  unfold actualOldPhysicalInner432 actualOldPhysicalComplexAction432
  simp_rw [star_sum,star_mul,Complex.star_def,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,
    Matrix.mul_apply,Matrix.transpose_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  calc
    _=∑i:B,∑a:A,∑j:B,(starRingEnd ℂ) (u i)*(L a i:ℂ)*(L a j:ℂ)*z j:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=∑i:B,∑j:B,∑a:A,(starRingEnd ℂ) (u i)*(L a i:ℂ)*(L a j:ℂ)*z j:=by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring

theorem actualOldPhysicalBasisMatrixInject432(D:Matrix (CC C) (CC C) ℝ)
    (h:∀a b:actualOldFullCoarseModeIndex432 M,
      (∑i:CC C,∑j:CC C,star (actualOldFullCoarseBasisMode432 a i)*
        (D i j:ℂ)*actualOldFullCoarseBasisMode432 b j)=0):D=0:=by
  classical
  let V:Matrix (CC C) (actualOldFullCoarseModeIndex432 M) ℂ:=
    Matrix.of (fun x a=>actualOldFullCoarseBasisMode432 a x)
  let D0:Matrix (CC C) (CC C) ℂ:=D.map Complex.ofReal
  have hV:V*Vᴴ=(M.val:ℂ)^4 • (1:Matrix (CC C) (CC C) ℂ):=by
    ext x y
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
      V,Matrix.of_apply]
    rw [actualOldFullCoarseBasisKernel432]
    by_cases hxy:x=y <;> simp [Matrix.one_apply,hxy]
  have hD:Vᴴ*D0*V=0:=by
    ext a b
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.map_apply,Matrix.of_apply,
      Matrix.zero_apply,V,D0,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact h a b
  have hz:(V*Vᴴ)*D0*(V*Vᴴ)=0:=by
    calc
      _=V*(Vᴴ*D0*V)*Vᴴ:=by simp only [Matrix.mul_assoc]
      _=0:=by rw [hD]; simp
  rw [hV,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul] at hz
  have hM:(M.val:ℂ)≠0:=by exact_mod_cast M.pos.ne'
  ext x y
  have he:=congrArg (fun A:Matrix (CC C) (CC C) ℂ=>A x y) hz
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,D0,Matrix.map_apply] at he
  have hd:(D x y:ℂ)=0:=(mul_eq_zero.mp he).resolve_left (mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hM))
  exact_mod_cast hd
end

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalGramPair432
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalBasisMatrixInject432
