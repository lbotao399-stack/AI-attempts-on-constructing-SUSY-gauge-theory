import ActualOldUncutPhysicalMNModeGram432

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

def actualOldFullCoarseModeIndex432(M:ℕ+):Type:=
  HistAlias M.val×HistDoubledTwo×Fin 3

local instance : Fintype (actualOldFullCoarseModeIndex432 M):=
  inferInstanceAs (Fintype (HistAlias M.val×HistDoubledTwo×Fin 3))

def actualOldFullCoarseBasisMode432(i:actualOldFullCoarseModeIndex432 M):CC C→ℂ:=
  actualOldFullCoarseBasis432 i.1 i.2.1 i.2.2

theorem actualOldFullCoarseBasisKernel432(x y:CC C):
    (∑i:actualOldFullCoarseModeIndex432 M,actualOldFullCoarseBasisMode432 i x*
      star (actualOldFullCoarseBasisMode432 i y))=
      if x=y then (M.val:ℂ)^4 else 0:=by
  classical
  unfold actualOldFullCoarseBasisMode432 actualOldFullCoarseBasis432 actualOldUncutCoarseMode432
    actualOldFullCoarseModeIndex432
  simp only [Fintype.sum_prod_type,map_mul,map_ite,map_one,map_zero]
  simp_rw [←actualOldNativeDFT432,actualOldNativeDFTConj432]
  rcases x with ⟨⟨x,I⟩,j,c⟩
  rcases y with ⟨⟨y,J⟩,k,d⟩
  by_cases hI:registeredDoubledFace I j=registeredDoubledFace J k <;> by_cases hc:c=d
  · subst d
    have he:(I,j)=(J,k):=actualOldDoubledFaceEquiv432.injective hI
    obtain ⟨hIJ,hjk⟩:=Prod.mk.inj he
    subst J k
    simp_rw [←mul_assoc]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_one]
    rw [actualOldNativeDFTColumnOrth432]
    simp
  all_goals
    have hn:((x,I),j,c)≠((y,J),k,d):=by
      intro h
      simp_all
    rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro v _
    apply Finset.sum_eq_zero
    intro z _
    split_ifs <;> simp_all

/-- Physical Gram matrix entry is the measured complex inner product
of actual column actions. This finite identity uses no analytic
closure and no added gauge color normalization. -/
theorem actualOldPhysicalGramPair432{A B:Type}[Fintype A][Fintype B]
    (L:Matrix A B ℝ)(u z:B→ℂ):
    actualOldPhysicalInner432 (actualPhysicalComplexMatrixAction432 L u)
      (actualPhysicalComplexMatrixAction432 L z)=
      ∑i:B,∑j:B,star (u i)*((L.transpose*L) i j:ℂ)*z j:=by
  unfold actualOldPhysicalInner432 actualPhysicalComplexMatrixAction432
  simp_rw [map_sum,map_mul,Complex.star_def,Complex.conj_ofReal,Finset.sum_mul,
    Finset.mul_sum,Matrix.mul_apply,Matrix.transpose_apply,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem actualOldPhysicalBasisMatrixInject432(D:Matrix (CC C) (CC C) ℝ)
    (h:∀a b:actualOldFullCoarseModeIndex432 M,
      (∑i:CC C,∑j:CC C,star (actualOldFullCoarseBasisMode432 a i)*
        (D i j:ℂ)*actualOldFullCoarseBasisMode432 b j)=0):D=0:=by
  classical
  ext x y
  have hz:(∑a:actualOldFullCoarseModeIndex432 M,∑b:actualOldFullCoarseModeIndex432 M,
    actualOldFullCoarseBasisMode432 a x*
      (∑i:CC C,∑j:CC C,star (actualOldFullCoarseBasisMode432 a i)*
        (D i j:ℂ)*actualOldFullCoarseBasisMode432 b j)*
      star (actualOldFullCoarseBasisMode432 b y))=0:=by simp_rw [h]; simp
  have hreindex:(∑a:actualOldFullCoarseModeIndex432 M,∑b:actualOldFullCoarseModeIndex432 M,
    actualOldFullCoarseBasisMode432 a x*
      (∑i:CC C,∑j:CC C,star (actualOldFullCoarseBasisMode432 a i)*
        (D i j:ℂ)*actualOldFullCoarseBasisMode432 b j)*
      star (actualOldFullCoarseBasisMode432 b y))=
    ∑i:CC C,∑j:CC C,
      (∑a:actualOldFullCoarseModeIndex432 M,actualOldFullCoarseBasisMode432 a x*
        star (actualOldFullCoarseBasisMode432 a i))*(D i j:ℂ)*
      (∑b:actualOldFullCoarseModeIndex432 M,actualOldFullCoarseBasisMode432 b j*
        star (actualOldFullCoarseBasisMode432 b y)):=by
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hreindex] at hz
  simp_rw [actualOldFullCoarseBasisKernel432] at hz
  have hM:(M.val:ℂ)≠0:=by exact_mod_cast M.pos.ne'
  have he:(M.val:ℂ)^4*(D x y:ℂ)*(M.val:ℂ)^4=0:=by
    simpa using hz
  have hd:(D x y:ℂ)=0:=by
    rcases mul_eq_zero.mp he with h|h
    · exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hM)
    · exact (pow_ne_zero _ hM h).elim
  exact_mod_cast hd

variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps

theorem actualOldUncutPhysicalMNGram432
    (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
      (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))))
    (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn S step row)))
    (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryN S step row)))
    (cutC:Paper.Lattice M)(hNM:N.val=step.L*M.val)
    (bank:∀a:HistAlias M.val,ActualOldCorrectedMeshSymbolGramInputs432 steps step row (actualOldMeshP432 a)):
    let L0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let K0:=actualOldUncutFlatN432 (M:=M) steps step row
    L0.transpose*L0+K0.transpose*K0=1:=by
  dsimp only
  apply sub_eq_zero.mp
  apply actualOldPhysicalBasisMatrixInject432
  intro a b
  obtain ⟨am,av,ac⟩:=a
  obtain ⟨bm,bv,bc⟩:=b
  have he:=actualOldPhysicalMNModeWholeGram432 steps step row hMf hMn hN cutC hNM bank
    am bm av bv ac bc
  dsimp only at he
  rw [actualOldPhysicalGramPair432,actualOldPhysicalGramPair432] at he
  change _=0
  simp only [actualOldFullCoarseBasisMode432,Matrix.sub_apply,Matrix.add_apply,Complex.ofReal_sub,
    Complex.ofReal_add,Matrix.one_apply,Complex.ofReal_ite,Complex.ofReal_one,Complex.ofReal_zero]
  simp_rw [mul_sub,sub_mul,mul_add,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  unfold actualOldPhysicalInner432 at he
  simpa [Finset.sum_ite_eq',Finset.mem_univ,if_true] using sub_eq_zero.mpr he

end
end Step17Source.Occupied.Marked
