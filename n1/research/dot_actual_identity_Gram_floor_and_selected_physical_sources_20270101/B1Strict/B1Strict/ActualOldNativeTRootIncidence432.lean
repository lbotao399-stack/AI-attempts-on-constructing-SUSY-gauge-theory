import ActualOldNativeTUniformContour432
import ActualOldNativeA0RootIncidenceRebound432

/-! Literal original corrected T at actual physical centered source,
exact row and column incidence, no finite-volume cardinal overprice. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
def actualTLiteralNativeCenteredPhysicalCoeff432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep){n:ℕ}(x:Fin 4→ZMod n)
    (i j:HistTwo)(z:LiftVector):ℝ:=
  actualPhysicalFourierCoefficient
    (actualOrdinaryCellSymbol step.L
      (fun l q=>actualRegularTAlias S step (fun k=>(q k:ℂ)) l)
      (fun k=>((x k).val%step.L:ℤ)-(((step.L-1)/2:ℕ):ℤ))) z i j
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
include hNM
theorem actualTNativeFineSourceFaceCard432(y:A0NativeSite432 M)(z:LiftVector):
    ((Finset.univ:Finset (A0NativeSite432 N×HistTwo)).filter
      (fun x=>actualA0NativeStationaryCoarseShift432 step x.1 z=y)).card≤6*step.L^4:=by
  classical
  have he:((Finset.univ:Finset (A0NativeSite432 N×HistTwo)).filter
      (fun x=>actualA0NativeStationaryCoarseShift432 step x.1 z=y))=
      ((Finset.univ:Finset (A0NativeSite432 N)).filter
      (fun x=>actualA0NativeStationaryCoarseShift432 step x z=y))×ˢ
        (Finset.univ:Finset HistTwo):=by
    ext x
    simp
  rw [he,Finset.card_product,Finset.card_univ,show Fintype.card HistTwo=6 by decide,mul_comm]
  exact Nat.mul_le_mul_left 6 (actualA0NativeFineSourceCard432 step hNM y z)

omit hNM

abbrev TNativeRootSlot432(n:ℕ+):Type:=A0NativeSite432 n×HistTwo

def actualTNativeRootCoeff432(S:ActualDiagonalPoleSplit)
    (x:TNativeRootSlot432 N)(y:TNativeRootSlot432 M)(z:LiftVector):ℝ:=
  if actualA0NativeStationaryCoarseShift432 step x.1 z=y.1 then
    actualTLiteralNativeCenteredPhysicalCoeff432 S step x.1 x.2 y.2 z else 0

theorem actualTNativeRootOnePrice432(S:ActualDiagonalPoleSplit)
    (η C:ℝ)(hP:∀(x:A0NativeSite432 N)(i j:HistTwo)(z:LiftVector),
      |actualTLiteralNativeCenteredPhysicalCoeff432 S step x i j z|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
    (x:TNativeRootSlot432 N)(y:TNativeRootSlot432 M)(z:LiftVector):
    |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z≤
      if actualA0NativeStationaryCoarseShift432 step x.1 z=y.1 then
        actualA0NativeRootScalarPrice432 η C z else 0:=by
  unfold actualTNativeRootCoeff432
  split
  · calc
      _≤(C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*
        actualA0NativeRootWeight432 η z:=
        mul_le_mul_of_nonneg_right (hP _ _ _ _) (Real.exp_pos _).le
      _=_:=by
        unfold actualA0NativeRootWeight432 actualA0NativeRootScalarPrice432
        rw [mul_assoc,←Real.exp_add]
        congr 1
        all_goals ring_nf
  · simp

variable (S:ActualDiagonalPoleSplit)(η C:ℝ)(hη:0<η)(hC:0≤C)
variable (hP:∀(x:A0NativeSite432 N)(i j:HistTwo)(z:LiftVector),
      |actualTLiteralNativeCenteredPhysicalCoeff432 S step x i j z|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
local notation "B"=>actualA0NativeRootScalarPrice432 η C
local notation "Mass"=>C*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4

include hη

include hP

theorem actualTNativeRootCompleteRow432(x:TNativeRootSlot432 N):
    Summable (fun z:LiftVector=>∑y:TNativeRootSlot432 M,
      |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)∧
    (∑'z:LiftVector,∑y:TNativeRootSlot432 M,
      |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤6*Mass:=by
  classical
  have hR:∀z:LiftVector,(∑y:TNativeRootSlot432 M,
      |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤6*B z:=by
    intro z
    calc
      _≤∑y:TNativeRootSlot432 M,if actualA0NativeStationaryCoarseShift432 step x.1 z=y.1
          then B z else 0:=Finset.sum_le_sum fun y _=>
             actualTNativeRootOnePrice432 step S η C hP x y z
      _=_:=by
        unfold TNativeRootSlot432
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp [nsmul_eq_mul,show Fintype.card HistTwo=6 by decide]
  have hS:Summable (fun z:LiftVector=>6*B z):=(actualA0NativeRootScalarSummable432 η C hη).mul_left 6
  have h0:∀z:LiftVector,0≤∑y:TNativeRootSlot432 M,
      |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z:=
    fun z=>Finset.sum_nonneg fun y _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have ht:=Summable.of_nonneg_of_le h0 hR hS
  refine ⟨ht,(ht.tsum_le_tsum hR hS).trans_eq ?_⟩
  rw [tsum_mul_left,actualA0NativeRootScalarMass432 η C hη]

include hNM hC

theorem actualTNativeRootCompleteColumn432(y:TNativeRootSlot432 M):
    Summable (fun z:LiftVector=>∑x:TNativeRootSlot432 N,
      |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)∧
    (∑'z:LiftVector,∑x:TNativeRootSlot432 N,
      |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤
        6*(step.L:ℝ)^4*Mass:=by
  classical
  have hR:∀z:LiftVector,(∑x:TNativeRootSlot432 N,
      |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤6*(step.L:ℝ)^4*B z:=by
    intro z
    calc
      _≤∑x:TNativeRootSlot432 N,if actualA0NativeStationaryCoarseShift432 step x.1 z=y.1
          then B z else 0:=Finset.sum_le_sum fun x _=>
             actualTNativeRootOnePrice432 step S η C hP x y z
      _=(((Finset.univ:Finset (TNativeRootSlot432 N)).filter
          (fun x=>actualA0NativeStationaryCoarseShift432 step x.1 z=y.1)).card:ℝ)*B z:=by
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast
        actualTNativeFineSourceFaceCard432 step hNM y.1 z)
        (mul_nonneg hC (Real.exp_pos _).le)
  have hS:Summable (fun z:LiftVector=>6*(step.L:ℝ)^4*B z):=
    (actualA0NativeRootScalarSummable432 η C hη).mul_left _
  have h0:∀z:LiftVector,0≤∑x:TNativeRootSlot432 N,
      |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z:=
    fun z=>Finset.sum_nonneg fun x _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have ht:=Summable.of_nonneg_of_le h0 hR hS
  refine ⟨ht,(ht.tsum_le_tsum hR hS).trans_eq ?_⟩
  rw [tsum_mul_left,actualA0NativeRootScalarMass432 η C hη]


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualTNativeRootCompleteRow432
#print axioms Step17Source.Occupied.Marked.actualTNativeRootCompleteColumn432
