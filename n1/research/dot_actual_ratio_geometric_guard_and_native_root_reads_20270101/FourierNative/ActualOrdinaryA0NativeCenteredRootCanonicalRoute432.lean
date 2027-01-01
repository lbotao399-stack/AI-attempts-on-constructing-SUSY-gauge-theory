import ActualOrdinaryA0NativeCenteredRootWeightedPrice432

/-! Physical fine lift of the same actual stationary A0 root.
Coordinates are the literal val/L parent and val mod L minus center
admitted by the centered Fourier source. Raw centered-parent wrappers
using another shifted base are not identified here. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)

def actualA0NativeCenteredRootSite432(y:A0NativeSite432 M):A0NativeSite432 N:=
  fun k=>((step.L*(y k).val+(step.L-1)/2:ℕ):ZMod N.val)

def actualA0NativeCenteredOffset432(x:A0NativeSite432 N):LiftVector:=
  fun k=>((x k).val%step.L:ℤ)-(((step.L-1)/2:ℕ):ℤ)

def actualA0NativeCenteredRootLift432(x:A0NativeSite432 N)(z:LiftVector):LiftVector:=
  fun k=>(step.L:ℤ)*z k-actualA0NativeCenteredOffset432 step x k

include hNM

theorem actualA0NativePhysicalCenteredCoord432(x:A0NativeSite432 N)(k:Fin 4):
    ((x k).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)=
      (step.L:ℤ)*(((actualA0NativeStationaryParent432 (M:=M) step x k).val):ℤ)+
      actualA0NativeCenteredOffset432 step x k:=by
  rw [actualA0NativeStationaryParentVal432 step hNM x k]
  unfold actualA0NativeCenteredOffset432
  have h:=Nat.mod_add_div (x k).val step.L
  omega

theorem actualA0NativeCenteredRootLiftEnd432(x:A0NativeSite432 N)(z:LiftVector)(k:Fin 4):
    x k+(actualA0NativeCenteredRootLift432 step x z k:ZMod N.val)=
      actualA0NativeCenteredRootSite432 step
        (actualA0NativeStationaryCoarseShift432 (M:=M) step x z) k:=by
  let y:=actualA0NativeStationaryCoarseShift432 (M:=M) step x z
  have hp:=actualA0NativePhysicalCenteredCoord432 step hNM x k
  have hz:(((actualA0NativeStationaryParent432 (M:=M) step x k).val:ℤ)+z k:ZMod M.val)=y k:=by
    simp [y,actualA0NativeStationaryCoarseShift432,Int.cast_add]
  obtain ⟨a,ha⟩:∃a:ℤ,((actualA0NativeStationaryParent432 (M:=M) step x k).val:ℤ)+z k=
    ((y k).val:ℤ)+(M.val:ℤ)*a:=(ZMod.intCast_eq_iff M.val _ _).mp (by simpa only [Int.cast_add] using hz)
  have he:((x k).val:ℤ)+actualA0NativeCenteredRootLift432 step x z k=
    (step.L:ℤ)*((y k).val:ℤ)+(((step.L-1)/2:ℕ):ℤ)+(N.val:ℤ)*a:=by
    unfold actualA0NativeCenteredRootLift432
    have hN:(N.val:ℤ)=(step.L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
    rw [hN]
    nlinarith [hp,congrArg (fun t:ℤ=>(step.L:ℤ)*t) ha]
  have he' := congrArg (fun t:ℤ=>(t:ZMod N.val)) he
  unfold actualA0NativeCenteredRootSite432
  change x k+_ = ((step.L*(y k).val+(step.L-1)/2:ℕ):ZMod N.val)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero] at he'
  simp only [Nat.cast_add,Nat.cast_mul]
  simpa using he'

omit hNM

theorem actualA0NativeCenteredOffsetAbs432(x:A0NativeSite432 N)(k:Fin 4):
    (actualA0NativeCenteredOffset432 step x k).natAbs≤step.L:=by
  unfold actualA0NativeCenteredOffset432
  have hm:=Nat.mod_lt (x k).val step.hL
  have hc:(step.L-1)/2<step.L:=by omega
  omega

theorem actualA0NativeCenteredRootRouteLength432(x:A0NativeSite432 N)(z:LiftVector):
    (canonicalRoute (actualA0NativeCenteredRootLift432 step x z)).length≤
      step.L*actualOrdinaryEllCoverLength432 z+4*step.L:=by
  rw [canonicalRoute_length]
  have h:∀k:Fin 4,(actualA0NativeCenteredRootLift432 step x z k).natAbs≤
        step.L*(z k).natAbs+step.L:=by
    intro k
    unfold actualA0NativeCenteredRootLift432
    calc
      _≤((step.L:ℤ)*z k).natAbs+(-actualA0NativeCenteredOffset432 step x k).natAbs:=
        Int.natAbs_add_le _ _
      _≤_:=by rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg]; exact Nat.add_le_add_left (actualA0NativeCenteredOffsetAbs432 step x k) _
  calc
    _≤∑k:Fin 4,(step.L*(z k).natAbs+step.L):=Finset.sum_le_sum fun k _=>h k
    _=_:=by simp [Finset.sum_add_distrib,←Finset.mul_sum,actualOrdinaryEllCoverLength432,nsmul_eq_mul]

/-- Explicit conversion from coarse lift half-rate to native fine
canonical route rate: the fixed centered offset costs at most 4L. -/
def actualA0NativeFineRootWeight432(η:ℝ)(x:A0NativeSite432 N)(z:LiftVector):ℝ:=
  Real.exp (η/(2*(step.L:ℝ))*
    (canonicalRoute (actualA0NativeCenteredRootLift432 step x z)).length)

theorem actualA0NativeFineRootWeightLe432(η:ℝ)(hη:0<η)
    (x:A0NativeSite432 N)(z:LiftVector):
    actualA0NativeFineRootWeight432 step η x z≤
      Real.exp (2*η)*actualA0NativeRootWeight432 η z:=by
  unfold actualA0NativeFineRootWeight432 actualA0NativeRootWeight432
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hp:(0:ℝ)≤η/(2*(step.L:ℝ)):=by positivity
  have hh:(canonicalRoute (actualA0NativeCenteredRootLift432 step x z)).length≤
      step.L*actualOrdinaryEllCoverLength432 z+4*step.L:=
    actualA0NativeCenteredRootRouteLength432 step x z
  have hr:((canonicalRoute (actualA0NativeCenteredRootLift432 step x z)).length:ℝ)≤
      (step.L:ℝ)*(actualOrdinaryEllCoverLength432 z:ℝ)+4*(step.L:ℝ):=by exact_mod_cast hh
  calc
    _≤η/(2*(step.L:ℝ))*((step.L:ℝ)*(actualOrdinaryEllCoverLength432 z:ℝ)+4*(step.L:ℝ)):=
      mul_le_mul_of_nonneg_left hr hp
    _=_:=by field_simp; ring

theorem actualA0NativeFineRootCompleteRow432(S:ActualDiagonalPoleSplit)
    (η C:ℝ)(hη:0<η)
    (hP:∀(x:A0NativeSite432 N)(i j:Fin 4)(z:LiftVector),
      |actualA0LiteralNativeCenteredPhysicalCoeff432 S step x i j z|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
    (x:A0NativeRootSlot432 N):
    Summable (fun z:LiftVector=>∑y:A0NativeRootSlot432 M,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeFineRootWeight432 step η x.1 z)∧
    (∑'z:LiftVector,∑y:A0NativeRootSlot432 M,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeFineRootWeight432 step η x.1 z)≤
        Real.exp (2*η)*(4*(C*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4)):=by
  obtain ⟨hs,hv⟩:=actualA0NativeRootCompleteRow432 (M:=M) step S η C hη hP x
  have hR:∀z:LiftVector,(∑y:A0NativeRootSlot432 M,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeFineRootWeight432 step η x.1 z)≤
        Real.exp (2*η)*(∑y:A0NativeRootSlot432 M,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z):=by
    intro z
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (actualA0NativeFineRootWeightLe432 step η hη x.1 z) (abs_nonneg _)
  have h0:∀z:LiftVector,0≤∑y:A0NativeRootSlot432 M,
    |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeFineRootWeight432 step η x.1 z:=
    fun z=>Finset.sum_nonneg fun y _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hS:=hs.mul_left (Real.exp (2*η))
  have ht:=Summable.of_nonneg_of_le h0 hR hS
  refine ⟨ht,(ht.tsum_le_tsum hR hS).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le

include hNM

theorem actualA0NativeFineRootCompleteColumn432(S:ActualDiagonalPoleSplit)
    (η C:ℝ)(hη:0<η)(hC:0≤C)
    (hP:∀(x:A0NativeSite432 N)(i j:Fin 4)(z:LiftVector),
      |actualA0LiteralNativeCenteredPhysicalCoeff432 S step x i j z|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
    (y:A0NativeRootSlot432 M):
    Summable (fun z:LiftVector=>∑x:A0NativeRootSlot432 N,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeFineRootWeight432 step η x.1 z)∧
    (∑'z:LiftVector,∑x:A0NativeRootSlot432 N,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeFineRootWeight432 step η x.1 z)≤
        Real.exp (2*η)*(4*(step.L:ℝ)^4*(C*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4)):=by
  obtain ⟨hs,hv⟩:=actualA0NativeRootCompleteColumn432 (N:=N) step hNM S η C hη hC hP y
  have hR:∀z:LiftVector,(∑x:A0NativeRootSlot432 N,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeFineRootWeight432 step η x.1 z)≤
        Real.exp (2*η)*(∑x:A0NativeRootSlot432 N,
      |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z):=by
    intro z
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (actualA0NativeFineRootWeightLe432 step η hη x.1 z) (abs_nonneg _)
  have h0:∀z:LiftVector,0≤∑x:A0NativeRootSlot432 N,
    |actualA0NativeRootCoeff432 step S x y z| *actualA0NativeFineRootWeight432 step η x.1 z:=
    fun z=>Finset.sum_nonneg fun x _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hS:=hs.mul_left (Real.exp (2*η))
  have ht:=Summable.of_nonneg_of_le h0 hR hS
  refine ⟨ht,(ht.tsum_le_tsum hR hS).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0NativePhysicalCenteredCoord432
#print axioms Step17Source.Occupied.Marked.actualA0NativeCenteredRootLiftEnd432
#print axioms Step17Source.Occupied.Marked.actualA0NativeCenteredRootRouteLength432

#print axioms Step17Source.Occupied.Marked.actualA0NativeFineRootWeightLe432
#print axioms Step17Source.Occupied.Marked.actualA0NativeFineRootCompleteRow432
#print axioms Step17Source.Occupied.Marked.actualA0NativeFineRootCompleteColumn432
