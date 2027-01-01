import ActualOrdinaryA0LiteralCenteredExplicitWeightedCover432

/-! Literal centered native physical A0 root incidence. The
original stationary row reads coarse parent(x)+integer lift,
same color, four ordered axes. Its finite residue determines
the fine source uniquely at fixed parent; no lattice-volume
factor. Physical Paper macro re-entry remains separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
abbrev A0NativeSite432(n:ℕ+):Type:=Fin 4→ZMod n.val
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)

def actualA0NativeStationaryParent432(x:A0NativeSite432 N):A0NativeSite432 M:=
  fun k=>((x k).val/step.L:ℕ)

def actualA0NativeStationaryCoarseShift432(x:A0NativeSite432 N)(z:LiftVector):A0NativeSite432 M:=
  fun k=>actualA0NativeStationaryParent432 step x k+(z k:ZMod M.val)

include hNM

theorem actualA0NativeStationaryParentVal432(x:A0NativeSite432 N)(k:Fin 4):
    (actualA0NativeStationaryParent432 (M:=M) step x k).val=(x k).val/step.L:=by
  have hx:(x k).val<N.val:=ZMod.val_lt _
  have hlt:(x k).val/step.L<M.val:=
    (Nat.div_lt_iff_lt_mul step.hL).mpr (by simpa [hNM,mul_comm] using hx)
  exact ZMod.val_natCast_of_lt hlt

theorem actualA0NativePhysicalResidueInjectiveOnParent432
    (x y:A0NativeSite432 N)
    (hp:actualA0NativeStationaryParent432 (M:=M) step x=
      actualA0NativeStationaryParent432 (M:=M) step y)
    (hr:actualA0PhysicalResidueDigit432 step x=actualA0PhysicalResidueDigit432 step y):x=y:=by
  funext k
  apply ZMod.val_injective
  have hp':(x k).val/step.L=(y k).val/step.L:=by
    rw [←actualA0NativeStationaryParentVal432 step hNM x k,
      ←actualA0NativeStationaryParentVal432 step hNM y k,hp]
  have hr':(x k).val%step.L=(y k).val%step.L:=by
    exact congrArg (fun r:HistAlias step.L=>(r k).val) hr
  rw [←Nat.mod_add_div (x k).val step.L,←Nat.mod_add_div (y k).val step.L,hp',hr']

/-- True physical root at each coarse site and lifted displacement.
For a fixed (coarse y,z), no more than L^4 fine sites; each
fine residue is an actual digit tuple. -/
theorem actualA0NativeFineSourceCard432(y:A0NativeSite432 M)(z:LiftVector):
    ((Finset.univ:Finset (A0NativeSite432 N)).filter
      (fun x=>actualA0NativeStationaryCoarseShift432 step x z=y)).card≤step.L^4:=by
  classical
  let Q:Finset (A0NativeSite432 N):=Finset.univ.filter
    (fun x=>actualA0NativeStationaryCoarseShift432 step x z=y)
  have hInj:Set.InjOn (actualA0PhysicalResidueDigit432 step (n:=N.val)) (↑Q : Set (A0NativeSite432 N)):=by
    intro x hx y' hy hr
    apply actualA0NativePhysicalResidueInjectiveOnParent432 step hNM x y' _ hr
    funext k
    have hx':actualA0NativeStationaryCoarseShift432 step x z=y:=
      (Finset.mem_filter.mp hx).2
    have hy':actualA0NativeStationaryCoarseShift432 step y' z=y:=
      (Finset.mem_filter.mp hy).2
    have he:=congrFun (hx'.trans hy'.symm) k
    exact add_right_cancel he
  have hc:=Finset.card_le_card_of_injOn (actualA0PhysicalResidueDigit432 step (n:=N.val))
    (fun _ _=>Finset.mem_univ _) hInj
  simpa [Q,HistAlias,Fintype.card_fun] using hc

theorem actualA0NativeFineSourceSpinCard432(y:A0NativeSite432 M)(z:LiftVector):
    ((Finset.univ:Finset (A0NativeSite432 N×Fin 4)).filter
      (fun x=>actualA0NativeStationaryCoarseShift432 step x.1 z=y)).card≤4*step.L^4:=by
  classical
  have he:((Finset.univ:Finset (A0NativeSite432 N×Fin 4)).filter
      (fun x=>actualA0NativeStationaryCoarseShift432 step x.1 z=y))=
      ((Finset.univ:Finset (A0NativeSite432 N)).filter
      (fun x=>actualA0NativeStationaryCoarseShift432 step x z=y))×ˢ
        (Finset.univ:Finset (Fin 4)):=by
    ext x
    simp
  rw [he,Finset.card_product,Finset.card_univ,Fintype.card_fin,mul_comm]
  exact Nat.mul_le_mul_left 4 (actualA0NativeFineSourceCard432 step hNM y z)

omit hNM

abbrev A0NativeRootSlot432(n:ℕ+):Type:=A0NativeSite432 n×Fin 4

def actualA0NativeRootCoeff432(S:ActualDiagonalPoleSplit)
    (x:A0NativeRootSlot432 N)(y:A0NativeRootSlot432 M)(z:LiftVector):ℝ:=
  if actualA0NativeStationaryCoarseShift432 step x.1 z=y.1 then
    actualA0LiteralNativeCenteredPhysicalCoeff432 S step x.1 x.2 y.2 z else 0

def actualA0NativeRootWeight432(η:ℝ)(z:LiftVector):ℝ:=
  Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))

def actualA0NativeRootScalarPrice432(η C:ℝ)(z:LiftVector):ℝ:=
  C*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))

theorem actualA0NativeRootOnePrice432(S:ActualDiagonalPoleSplit)
    (η C:ℝ)(hP:∀(x:A0NativeSite432 N)(i j:Fin 4)(z:LiftVector),
      |actualA0LiteralNativeCenteredPhysicalCoeff432 S step x i j z|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
    (x:A0NativeRootSlot432 N)(y:A0NativeRootSlot432 M)(z:LiftVector):
    |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z≤
      if actualA0NativeStationaryCoarseShift432 step x.1 z=y.1 then
        actualA0NativeRootScalarPrice432 η C z else 0:=by
  unfold actualA0NativeRootCoeff432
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
variable (hP:∀(x:A0NativeSite432 N)(i j:Fin 4)(z:LiftVector),
      |actualA0LiteralNativeCenteredPhysicalCoeff432 S step x i j z|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
local notation "B"=>actualA0NativeRootScalarPrice432 η C
local notation "Mass"=>C*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4

include hη

theorem actualA0NativeRootScalarSummable432:Summable B:=
  (actualA0FixedLiftMassSummable432 (η/2) (by linarith [hη])).mul_left C

theorem actualA0NativeRootScalarMass432:(∑'z:LiftVector,B z)=Mass:=by
  unfold actualA0NativeRootScalarPrice432
  rw [tsum_mul_left]
  exact congrArg (C*·) (actualA0FixedLiftMassExact432 (η/2) (by linarith [hη]))

include hP

theorem actualA0NativeRootCompleteRow432(x:A0NativeRootSlot432 N):
    Summable (fun z:LiftVector=>∑y:A0NativeRootSlot432 M,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)∧
    (∑'z:LiftVector,∑y:A0NativeRootSlot432 M,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤4*Mass:=by
  classical
  have hR:∀z:LiftVector,(∑y:A0NativeRootSlot432 M,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤4*B z:=by
    intro z
    calc
      _≤∑y:A0NativeRootSlot432 M,if actualA0NativeStationaryCoarseShift432 step x.1 z=y.1
          then B z else 0:=Finset.sum_le_sum fun y _=>
             actualA0NativeRootOnePrice432 step S η C hP x y z
      _=_:=by
        unfold A0NativeRootSlot432
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_eq',nsmul_eq_mul]
  have hS:Summable (fun z:LiftVector=>4*B z):=(actualA0NativeRootScalarSummable432 η C hη).mul_left 4
  have h0:∀z:LiftVector,0≤∑y:A0NativeRootSlot432 M,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z:=
    fun z=>Finset.sum_nonneg fun y _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have ht:=Summable.of_nonneg_of_le h0 hR hS
  refine ⟨ht,(ht.tsum_le_tsum hR hS).trans_eq ?_⟩
  rw [tsum_mul_left,actualA0NativeRootScalarMass432 η C hη]

include hNM hC

theorem actualA0NativeRootCompleteColumn432(y:A0NativeRootSlot432 M):
    Summable (fun z:LiftVector=>∑x:A0NativeRootSlot432 N,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)∧
    (∑'z:LiftVector,∑x:A0NativeRootSlot432 N,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤
        4*(step.L:ℝ)^4*Mass:=by
  classical
  have hR:∀z:LiftVector,(∑x:A0NativeRootSlot432 N,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤4*(step.L:ℝ)^4*B z:=by
    intro z
    calc
      _≤∑x:A0NativeRootSlot432 N,if actualA0NativeStationaryCoarseShift432 step x.1 z=y.1
          then B z else 0:=Finset.sum_le_sum fun x _=>
             actualA0NativeRootOnePrice432 step S η C hP x y z
      _=(((Finset.univ:Finset (A0NativeRootSlot432 N)).filter
          (fun x=>actualA0NativeStationaryCoarseShift432 step x.1 z=y.1)).card:ℝ)*B z:=by
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast
        actualA0NativeFineSourceSpinCard432 step hNM y.1 z)
        (mul_nonneg hC (Real.exp_pos _).le)
  have hS:Summable (fun z:LiftVector=>4*(step.L:ℝ)^4*B z):=
    (actualA0NativeRootScalarSummable432 η C hη).mul_left _
  have h0:∀z:LiftVector,0≤∑x:A0NativeRootSlot432 N,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z:=
    fun z=>Finset.sum_nonneg fun x _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have ht:=Summable.of_nonneg_of_le h0 hR hS
  refine ⟨ht,(ht.tsum_le_tsum hR hS).trans_eq ?_⟩
  rw [tsum_mul_left,actualA0NativeRootScalarMass432 η C hη]

end

noncomputable section
/-- Common strip price survives the complete actual native root endpoint sums.
The constants precede both modular periods. -/
def ActualA0NativeCenteredRootWeightedPrice432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep):Prop:=
  ∃η C:ℝ,0<η∧0≤C∧∀(N M:ℕ+),N.val=step.L*M.val→
    (∀x:A0NativeRootSlot432 N,
      Summable (fun z:LiftVector=>∑y:A0NativeRootSlot432 M,
        |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)∧
      (∑'z:LiftVector,∑y:A0NativeRootSlot432 M,
        |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤
        4*(C*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4))∧
    (∀y:A0NativeRootSlot432 M,
      Summable (fun z:LiftVector=>∑x:A0NativeRootSlot432 N,
        |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)∧
      (∑'z:LiftVector,∑x:A0NativeRootSlot432 N,
        |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤
        4*(step.L:ℝ)^4*(C*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4))

theorem actualA0NativeCenteredRootWeightedFromLiteral432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (h:ActualA0LiteralNativeCenteredExplicitWeightedCover432 S step):
    ActualA0NativeCenteredRootWeightedPrice432 S step:=by
  obtain ⟨η,C,hη,hC,hB⟩:=h
  refine ⟨η,C,hη,hC,?_⟩
  intro N M hNM
  exact ⟨fun x=>actualA0NativeRootCompleteRow432 step S η C hη
      (fun x i j=> (hB N.val x i j).1) x,
    fun y=>actualA0NativeRootCompleteColumn432 step hNM S η C hη hC
      (fun x i j=> (hB N.val x i j).1) y⟩

theorem actualFlagshipBareA0NativeCenteredRootWeightedPrice432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0NativeCenteredRootWeightedPrice432 (actualOrdinaryBareDiagonalHistory432 steps) step:=
  actualA0NativeCenteredRootWeightedFromLiteral432 _ step
    (actualFlagshipBareA0LiteralNativeCenteredExplicitWeightedCover432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

theorem actualHardTwoA0NativeCenteredRootWeightedPrice432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0NativeCenteredRootWeightedPrice432 (actualDiagonalHistory steps) step:=
  actualA0NativeCenteredRootWeightedFromLiteral432 _ step
    (actualHardTwoA0LiteralNativeCenteredExplicitWeightedCover432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0NativePhysicalResidueInjectiveOnParent432
#print axioms Step17Source.Occupied.Marked.actualA0NativeFineSourceSpinCard432
#print axioms Step17Source.Occupied.Marked.actualA0NativeRootCompleteRow432
#print axioms Step17Source.Occupied.Marked.actualA0NativeRootCompleteColumn432

#print axioms Step17Source.Occupied.Marked.actualFlagshipBareA0NativeCenteredRootWeightedPrice432
#print axioms Step17Source.Occupied.Marked.actualHardTwoA0NativeCenteredRootWeightedPrice432
