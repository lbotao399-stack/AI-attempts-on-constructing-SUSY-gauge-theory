import ActualOldNativeA0UniformContourDelta432
import ActualOrdinaryEllCoverGeomCore432

/-! Coimport-safe original literal centered root source. The original
geometry, coefficient, mass and incidence proof bodies below are
unchanged from the historical root modules. Only the obsolete fixed
analytic/donor import graph is removed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
def actualA0CenteredResidueLift432 (step:ActualOrdinaryHistoryStep)(r:HistAlias step.L):LiftVector:=
  fun i=>((r i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)
def actualA0PhysicalResidueDigit432 (step:ActualOrdinaryHistoryStep){n:ℕ}(x:Fin 4→ZMod n):HistAlias step.L:=
  fun i=>⟨(x i).val%step.L,Nat.mod_lt _ step.hL⟩
theorem actualA0PhysicalResidueLiftFormula432 (step:ActualOrdinaryHistoryStep){n:ℕ}(x:Fin 4→ZMod n)(i:Fin 4):
    actualA0CenteredResidueLift432 step (actualA0PhysicalResidueDigit432 step x) i=
      ((x i).val%step.L:ℤ)-(((step.L-1)/2:ℕ):ℤ):=rfl
end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
def actualA0LiteralNativeCenteredPhysicalCoeff432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep){n:ℕ}(x:Fin 4→ZMod n)
    (i j:Fin 4)(z:LiftVector):ℝ:=
  actualPhysicalFourierCoefficient
    (actualOrdinaryCellSymbol step.L
      (fun l q=>actualRegularA0Alias S step (fun k=>(q k:ℂ)) l)
      (fun k=>((x k).val%step.L:ℤ)-(((step.L-1)/2:ℕ):ℤ))) z i j

def actualA0FixedLiftMass432(η:ℝ):ℝ:=
  ∑'z:LiftVector,Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))

theorem actualA0FixedLiftMassSummable432(η:ℝ)(hη:0<η):
    Summable (fun z:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  have h:=actualOrdinaryEllCoverGeomSummable432 (Real.exp (-η))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))
  convert h using 1
  funext z
  rw [←Real.exp_nat_mul]
  congr 1
  ring

theorem actualA0FixedSignedGeoReal432(q:ℝ)(hq:0≤q)(hq1:q<1):
    (∑'n:ℤ,q^n.natAbs)=(1+q)/(1-q):=by
  rw [←tsum_nat_add_neg_add_one (actualSummableSignedGeom432 q hq hq1)]
  have he:∀n:ℕ,q^((n:ℤ).natAbs)+q^(-((n:ℤ)+1)).natAbs=(1+q)*q^n:=by
    intro n
    rw [Int.natAbs_neg,←Int.natCast_succ,Int.natAbs_natCast,Int.natAbs_natCast,pow_succ]
    ring
  simp_rw [he]
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv]

theorem actualA0FixedLiftGeoReal432(q:ℝ)(hq:0≤q)(hq1:q<1):
    (∑'z:LiftVector,q^actualOrdinaryEllCoverLength432 z)=((1+q)/(1-q))^4:=by
  let f:ℤ→ℝ:=fun n=>q^n.natAbs
  have hf:Summable f:=actualSummableSignedGeom432 q hq hq1
  have hf0:0≤f:=fun _=>pow_nonneg hq _
  let f2:ℤ×ℤ→ℝ:=fun p=>f p.1*f p.2
  let f3:ℤ×ℤ×ℤ→ℝ:=fun p=>f p.1*f2 p.2
  let f4:ℤ×ℤ×ℤ×ℤ→ℝ:=fun p=>f p.1*f3 p.2
  have h2:Summable f2:=actualSummableNonnegativeProduct432 f f hf hf hf0 hf0
  have h3:Summable f3:=actualSummableNonnegativeProduct432 f f2 hf h2 hf0
    (fun p=>mul_nonneg (hf0 _) (hf0 _))
  have h4:Summable f4:=actualSummableNonnegativeProduct432 f f3 hf h3 hf0
    (fun p=>mul_nonneg (hf0 _) (mul_nonneg (hf0 _) (hf0 _)))
  have h2eq:(∑'p,f2 p)=(∑'n,f n)*(∑'n,f n):=(hf.tsum_mul_tsum hf h2).symm
  have h3eq:(∑'p,f3 p)=(∑'n,f n)*(∑'p,f2 p):=(hf.tsum_mul_tsum h2 h3).symm
  have h4eq:(∑'p,f4 p)=(∑'n,f n)*(∑'p,f3 p):=(hf.tsum_mul_tsum h3 h4).symm
  rw [←actualOrdinaryEllLiftEquiv432.symm.tsum_eq]
  have he:∀p:ℤ×ℤ×ℤ×ℤ,q^actualOrdinaryEllCoverLength432
      (actualOrdinaryEllLiftEquiv432.symm p)=f4 p:=by
    intro p
    simp [actualOrdinaryEllLiftEquiv432,actualOrdinaryEllCoverLength432,Fin.sum_univ_four,
      pow_add,f,f2,f3,f4,mul_assoc]
  simp_rw [he,h4eq,h3eq,h2eq]
  unfold f
  rw [actualA0FixedSignedGeoReal432 q hq hq1]
  ring

theorem actualA0FixedLiftMassExact432(η:ℝ)(hη:0<η):
    actualA0FixedLiftMass432 η=
      ((1+Real.exp (-η))/(1-Real.exp (-η)))^4:=by
  unfold actualA0FixedLiftMass432
  have he:∀z:LiftVector,Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))=
      (Real.exp (-η))^actualOrdinaryEllCoverLength432 z:=by
    intro z
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  exact actualA0FixedLiftGeoReal432 _ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))

end Step17Source.Occupied.Marked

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

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualA0NativeRootCompleteRow432
#print axioms Step17Source.Occupied.Marked.actualA0NativeRootCompleteColumn432
