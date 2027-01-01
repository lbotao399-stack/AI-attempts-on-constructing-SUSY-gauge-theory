import ActualOldSignedRatioOriginalFullFiberMayerMove432

/-! Direct literal original LINEAR ratio label full 3-color
Mayer block, complementing the arbitrary ordered quadratic
source. Actual full selected Gram/source/window residual and
the same physical standardized endpoint color transform.
No per-label or arbitrary selected-subset covariance. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
  XuGap.ActualFiniteSU2OverlapU01
open Matrix
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I I':Type}[Fintype I][DecidableEq I][Fintype I'][DecidableEq I']
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable (Q:Matrix Col Col ℝ)(O:NativeWindowRoster Col)(s:Col→ℝ)
variable (β:ℂ)(g:ℝ)(loc:I↪Col)
variable (allColor:∀i:I,∀c:Fin 3,∃j:I,loc j=((loc i).1,c))
variable (z:I→ℝ)

def actualOldRatioOriginalLinearColorVariant432(i:I)(c:Fin 3):RatioLabel Col I:=
  actualOldRatioLinearColorVariant432 loc allColor i c

theorem actualOldRatioOriginalLinearColorVariantInj432(i:I):
    Function.Injective (actualOldRatioOriginalLinearColorVariant432 loc allColor i):=by
  intro c d h
  change RatioLabel.linear (actualOldRatioEndpointColor432 loc allColor i c)=
    RatioLabel.linear (actualOldRatioEndpointColor432 loc allColor i d) at h
  have he:actualOldRatioEndpointColor432 loc allColor i c=
      actualOldRatioEndpointColor432 loc allColor i d:=RatioLabel.linear.inj h
  have hh:=congrArg (fun j=>(loc j).2) he
  simpa [actualOldRatioEndpointColorLoc432] using hh

theorem actualOldRatioOriginalLinearColorVariantSurj432(i:I)(a:RatioLabel Col I)
    (ha:actualOldRatioPhysicalChainKey432 loc a=
      actualOldRatioPhysicalChainKey432 loc (.linear i)):
    ∃c:Fin 3,actualOldRatioOriginalLinearColorVariant432 loc allColor i c=a:=by
  cases a with
  | quadratic a b x l=>simp [actualOldRatioPhysicalChainKey432] at ha
  | linear j=>
    have he:(loc j).1=(loc i).1:=by simpa [actualOldRatioPhysicalChainKey432] using ha
    refine ⟨(loc j).2,?_⟩
    unfold actualOldRatioOriginalLinearColorVariant432 actualOldRatioLinearColorVariant432
    congr 1
    apply loc.injective
    rw [actualOldRatioEndpointColorLoc432]
    exact Prod.ext he.symm rfl

def actualOldRatioOriginalLinearFiberEquiv432(i:I):
    Fin 3≃{a:RatioLabel Col I//actualOldRatioPhysicalChainKey432 loc a=
      actualOldRatioPhysicalChainKey432 loc (.linear i)}:=
  Equiv.ofBijective (fun c=>⟨actualOldRatioOriginalLinearColorVariant432 loc allColor i c,
    actualOldRatioLinearColorVariantKey432 loc allColor i c⟩)
    ⟨fun c d he=>actualOldRatioOriginalLinearColorVariantInj432 loc allColor i (congrArg Subtype.val he),
      fun a=>by
        obtain ⟨c,hc⟩:=actualOldRatioOriginalLinearColorVariantSurj432 loc allColor i a.val a.property
        exact ⟨c,Subtype.ext hc⟩⟩

theorem actualOldRatioOriginalLinearFullExponent432(i:I):
    (∑c:Fin 3,ratioExponent Q O s β g loc z
      (actualOldRatioOriginalLinearColorVariant432 loc allColor i c))=
      (-β*(g:ℂ))*
      (dotProduct (fun c=>(Q*ᵥactualFullMean Q O s+s) ((loc i).1,c))
        (actualOldRatioEndpointBlockValue432 loc allColor z i):ℝ):=by
  simp only [actualOldRatioOriginalLinearColorVariant432,actualOldRatioLinearColorVariant432,ratioExponent,ratioCoefficient,ratioEndpoints,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    actualOldRatioEndpointColorLoc432,actualOldRatioEndpointBlockValue432,
    dotProduct,←mul_assoc,←Finset.mul_sum]
  push_cast
  ring

def actualOldRatioOriginalLinearFullFiberMayer432(i:I):ℂ:=
  actualOldNonemptyMayerSubset432 (Finset.univ:Finset (Fin 3))
    (fun c=>Complex.exp (ratioExponent Q O s β g loc z
      (actualOldRatioOriginalLinearColorVariant432 loc allColor i c))-1)

variable (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(Ubar:Config N.val)
local notation "P"=>actualOldPhysicalSignedCoordinateO432 cut h Ubar
local notation "p"=>actualOldSignedNativeStoredEquiv432 cut h
local notation "R" e=>actualOldSignedStoredColorBlock432 cut h Ubar e
variable (Q':Matrix Col Col ℝ)(O':NativeWindowRoster Col)(s':Col→ℝ)
variable (loc':I'↪Col)(allColor':∀i:I',∀c:Fin 3,∃j:I',loc' j=((loc' i).1,c))
variable (z':I'→ℝ)
variable (hResidual:Q'*ᵥactualFullMean Q' O' s'+s'=P*ᵥ(Q*ᵥactualFullMean Q O s+s))

theorem actualOldSignedRatioOriginalLinearFullExponentMove432(i:I)(i':I')
    (hi:p (loc' i').1=(loc i).1)
    (hZ:actualOldRatioEndpointBlockValue432 loc' allColor' z' i'=
      R (loc' i').1*ᵥactualOldRatioEndpointBlockValue432 loc allColor z i):
    (∑c:Fin 3,ratioExponent Q' O' s' β g loc' z'
      (actualOldRatioOriginalLinearColorVariant432 loc' allColor' i' c))=
      ∑c:Fin 3,ratioExponent Q O s β g loc z
      (actualOldRatioOriginalLinearColorVariant432 loc allColor i c):=by
  rw [actualOldRatioOriginalLinearFullExponent432,actualOldRatioOriginalLinearFullExponent432,
    hResidual,actualOldSignedRatioPhysicalVectorMove432 cut h Ubar,hi,hZ,
    actualOldPhysicalRatioLinearColorSum432 (R (loc' i').1)
      (actualOldSignedStoredColorBlockL432 cut h Ubar (loc' i').1)]

theorem actualOldSignedRatioOriginalLinearFullFiberMayerMove432(i:I)(i':I')
    (hi:p (loc' i').1=(loc i).1)
    (hZ:actualOldRatioEndpointBlockValue432 loc' allColor' z' i'=
      R (loc' i').1*ᵥactualOldRatioEndpointBlockValue432 loc allColor z i):
    actualOldRatioOriginalLinearFullFiberMayer432 Q' O' s' β g loc' allColor' z' i'=
      actualOldRatioOriginalLinearFullFiberMayer432 Q O s β g loc allColor z i:=by
  unfold actualOldRatioOriginalLinearFullFiberMayer432
  rw [actualOldMayerNonemptyExpEq432,actualOldMayerNonemptyExpEq432,
    actualOldSignedRatioOriginalLinearFullExponentMove432 Q O s β g loc allColor z
      cut h Ubar Q' O' s' loc' allColor' z' hResidual i i' hi hZ]

theorem actualOldSignedRatioOriginalLinearFullFiberMayerAnti432(i:I)(i':I')
    (hi:p (loc' i').1=(loc i).1)
    (hZ:actualOldRatioEndpointBlockValue432 loc' allColor' z' i'=
      R (loc' i').1*ᵥactualOldRatioEndpointBlockValue432 loc allColor z i):
    actualOldRatioOriginalLinearFullFiberMayer432 Q' O' s' (star β) g loc' allColor' z' i'=
      star(actualOldRatioOriginalLinearFullFiberMayer432 Q O s β g loc allColor z i):=by
  rw [←actualOldSignedRatioOriginalLinearFullFiberMayerMove432 Q O s β g loc allColor z
      cut h Ubar Q' O' s' loc' allColor' z' hResidual i i' hi hZ]
  unfold actualOldRatioOriginalLinearFullFiberMayer432
  rw [actualOldMayerNonemptyExpEq432,actualOldMayerNonemptyExpEq432]
  simp [actualOldRatioOriginalQuadraticExponentConj432,←map_sum,←Complex.exp_conj,map_sub]

end
end Step17Source.Occupied.Marked
