import ActualPaperNativeRootedStandard432
/-!
The literal scalar Ionic prefix of Beau.Sign and Beau.Pour, isolated
from their unrelated later regular decomposition dependencies. Native
types of the coefficient map, physical Hub, cutoff budget and affine
directions are retained. Original-name Beau coimport remains separate.
-/
set_option autoImplicit false
namespace Paper.NativeBeauPrefix432
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open scoped Classical BigOperators ContDiff Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
variable {n:Side}
abbrev pot(x:Finset (Dwell n)):Cipher n→L[ℝ]ℂ:=
  LinearMap.toContinuousLinearMap {toFun:=fun i=> crumb i.val x, map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
abbrev spark (o:Seat n)(U:InkD n):Prop:=
  pot (n:=n) ∅ (U 1) = 0 ∧∀ (x y: tangD n),IsAffineDirection o x→IsAffineDirection o y→
    iteratedFDeriv ℝ 2 (pot ∅ ∘ U ∘ increment 1) 0 ![x,y]=0
abbrev Pave(P:BudgetPoint)(Z:ℕ)(X': Support (More n)):Prop:= (coverNumber P.B X')^3 < Z
abbrev Ionic(P:BudgetPoint)(L:ℕ)(R:RegBudget n):Prop:=
  ∀ (X:Scree.Hub n), Nonwrapping X.val.2 X.val.1 → Pave P L X.val.2 → spark X.val.1 (R X)
theorem actualRootedIonicPrefix432(c:Clip)(β:ℝ)(b:BudgetPoint)(L j:ℕ)(M:Male):
    Ionic b L (actualPaperNativeRootedRegArray432 (n:=n) c β):=by
  intro X hX _
  have H:=actualPaperNativeRootedStandard432 (n:=n) c β b j M
  exact ⟨H.void1 X,fun x y hx hy=>H.pot1 X hX x y hx hy⟩
end
end Paper.NativeBeauPrefix432
#print axioms Paper.NativeBeauPrefix432.actualRootedIonicPrefix432

/-!
Literal source prefixes from Prism.Meter, Haro.Cubit / Ledge / Power /
Lantern / Fig, and Song.Jags. All concrete native physical site, spin,
color, anti-periodic wind, signed lift roster and projection structures
are retained. No original-name Haro/Beau coimport is asserted.
-/
set_option autoImplicit false
namespace Paper.NativeHaroPrefix432
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.CF.Scroll YM.CF.Rush YM.CF.Paige YM.CF.Tap YM.Lattice YM.RG YM.Wilson YM.WilsonStartup YM.Bloch YM.Laurent Matrix Finset
open scoped Classical BigOperators InnerProductSpace Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1200000
def portB {κ:Type*}[LinearOrder κ][Fintype κ](F:FC κ)(i j:κ):ℂ:=
  inner ℂ (acts (put i*put j) (vacuum κ)) (acts F (vacuum κ))
def orbitPH {i:Type*}[LinearOrder i][Fintype i](F:Pastry.ribbon i):Op i:=
  Matrix.of fun x y=>portB F.val (true,x) (false,y)
variable {n:Side}
abbrev rentH(F:Op (Single n)):= (love n).symm F
abbrev matPH(F:Op (Single n))(x y:Site n):= Scroll.tap (rentH F) x y
def tapH(F:Op (Single n))(x:Cover):Pal:= Rush.wind (0:Site n) x • matPH F 0 (wrap n x)
def porchY(n:Side):Finset Cover:= Finset.univ.image fun i:Site n × Signed=> i.2.act (lift i.1)
def portY(x:Site n):Finset Cover:= (porchY n).filter fun y=>wrap n y=x
def loft(F:Op (Single n))(z:Cover):Pal:= if z∈porchY n then ((portY (wrap n z)).card:ℝ)⁻¹ • tapH F z else 0
def heroP(F:Op (Single n))(p:Momentum):Pal:= ∑ i∈ porchY n, mode p i • loft F i
def StackL (A:Hub n→ InkD n)(S:Finset (Hub n)):Op (Single n):= ∑ i∈ S,orbitPH (A i 1)
abbrev mintv (S0:Finset (Scree.Hub n))(k:ℕ)(M:Male)(E:RegBudget n):Prop:=
  Tap.NullW (Tap.potion k M (heroP (StackL E S0)))
theorem actualRootedRegFlatPrefix432(c:Clip)(β:ℝ)(X:Hub n):
    actualPaperNativeRootedRegArray432 c β X 1=0:=by
  unfold actualPaperNativeRootedRegArray432
  rw [actualPaperNativeRootedZero432,map_zero]
theorem actualRootedStackZeroPrefix432(c:Clip)(β:ℝ)(S:Finset (Hub n)):
    StackL (actualPaperNativeRootedRegArray432 c β) S=0:=by
  unfold StackL
  apply Finset.sum_eq_zero
  intro i _
  rw [actualRootedRegFlatPrefix432]
  ext x y
  simp [orbitPH,portB,act_zero]
theorem actualHeroZeroPrefix432(n:Side):heroP (0:Op (Single n))=0:=by
  funext p
  unfold heroP
  apply Finset.sum_eq_zero
  intro i hi
  rw [loft,if_pos hi]
  have h:matPH (0:Op (Single n)) 0 (wrap n i)=0:=by
    unfold matPH rentH
    rw [map_zero]
    rfl
  simp [tapH,h]
theorem actualRootedMintPrefix432(c:Clip)(β:ℝ)(S:Finset (Hub n))(j:ℕ)(M:Male):
    mintv S j M (actualPaperNativeRootedRegArray432 c β):=by
  unfold mintv
  rw [actualRootedStackZeroPrefix432,actualHeroZeroPrefix432]
  have he:Tap.potion j M (0:Momentum→Pal)=0:=by funext p;simp [Tap.potion]
  rw [he]
  exact ⟨rfl,fun i=>hasDerivAt_const ..⟩
end
end Paper.NativeHaroPrefix432
#print axioms Paper.NativeHaroPrefix432.actualRootedRegFlatPrefix432
#print axioms Paper.NativeHaroPrefix432.actualRootedStackZeroPrefix432
#print axioms Paper.NativeHaroPrefix432.actualHeroZeroPrefix432
#print axioms Paper.NativeHaroPrefix432.actualRootedMintPrefix432
