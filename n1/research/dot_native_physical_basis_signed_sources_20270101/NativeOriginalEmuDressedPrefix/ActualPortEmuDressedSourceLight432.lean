import ActualPortMarkedSignedReader432
import YM.CF.Dial.Shawl
import YM.CF.Rush.Arch
import YM.CF.Tulip.Volt
import YM.CF.Matter.Rep
/-! Native source-body replay of Emu.Fill and Emu.Town. The same physical
AP wind, doubled Wilson path, SU(2) matter map and gain R are used. The
small Wing record reproduces a.a,a.x,a.ord; the original heavy Emu
module names are not imported by this light closure. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush Matrix Finset
open scoped Matrix Kronecker InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}

structure ActualPortEmuWingLight432 where
  a:SpinIdx
  x:Slot
  ord:Lattice.Order

def actualPortEmuHub432(a:ActualPortEmuWingLight432)(o:Site N)(z:Cover):Single N:=
  ((o+wrap N z,a.a),a.x)

def actualPortEmuStem432(o:Site N)(z:Cover)(a:ActualPortEmuWingLight432)(U:Bkg (More N))(h:E):E:=
  (travel U (node o) (leap z a.ord))⁻¹*h

abbrev actualPortEmuCote432(K:UNI Slot):UNI (Single N):=
  ⟨jump (Equiv.refl _) (fun _=>K.val),jump_unitary _ _ (fun _=>K.property)⟩

def actualPortEmuHint432(o:Site N)(z:Cover)(a:ActualPortEmuWingLight432)(U:Bkg (More N))(h:E):Ket (Single N):=
  wind o z • acts (actualPortEmuCote432 (matter (actualPortEmuStem432 o z a U h))).val
    (basisKet (actualPortEmuHub432 a o z))

def actualPortEmuSign432(a:ActualPortEmuWingLight432):Bool:=decide (a.a∉plusHalf)
def actualPortEmuGain432(R:ℝ):ℂ:=(Real.sqrt (R^3):ℝ)

def actualPortEmuNac432(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(a:Cover×ActualPortEmuWingLight432):Bool×Ket (Single N):=
  let b:=actualPortEmuSign432 a.2
  let x:=actualPortEmuGain432 R • actualPortEmuHint432 o a.1 a.2 U t
  (b,if b then -x else x)

theorem actualPortEmuTint432(o:Site N)(z:Cover)(a:ActualPortEmuWingLight432)(k:E):
    acts (actualPortEmuCote432 (matter k)).val (basisKet (actualPortEmuHub432 a o z))=
      ∑ i:Slot,(matter k).val i a.x • basisKet ((actualPortEmuHub432 a o z).1,i):=by
  let A:=actualPortEmuHub432 a o z
  apply PiLp.ext
  intro j
  rw [basis_act]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,basis_apply,ite_true,WithLp.ofLp_smul,Pi.smul_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero]
  rcases j with ⟨j,i⟩
  rw [sum_eq_single i]
  swap
  · intro m _ e
    rw [if_neg (fun w=>e (Prod.mk.inj w).2.symm)]
  swap
  · simp
  change jump _ _ _ _=_
  rw [jump_apply]
  simp only [Equiv.refl_apply,Prod.mk.injEq,and_self,and_true,eq_self]
  rfl

theorem actualPortEmuHintExactColor432(o:Site N)(z:Cover)(a:ActualPortEmuWingLight432)
    (U:Bkg (More N))(h:E):
    actualPortEmuHint432 o z a U h =
      wind o z • ∑ i:Slot,(matter (actualPortEmuStem432 o z a U h)).val i a.x •
        basisKet ((actualPortEmuHub432 a o z).1,i):=by
  unfold actualPortEmuHint432
  rw [actualPortEmuTint432]

theorem actualPortEmuWingMatrix432(x y:Single N):
    tickA N x y=if x=y ∧ x.1.2∈plusHalf then 1 else 0:=by
  change cutM _ (helix N x) (helix N y) = _
  rw [cutM,Matrix.diagonal_apply]
  simp [upperP,helix,Matrix.diagonal_apply]
  grind

theorem actualPortEmuHinge432(o:Site N)(z:Cover)(a:ActualPortEmuWingLight432)(U:Bkg (More N))(p:E):
    acts (tickA N) (actualPortEmuHint432 o z a U p)=
      if actualPortEmuSign432 a then 0 else actualPortEmuHint432 o z a U p:=by
  have he(i:Slot):acts (tickA N) (basisKet ((actualPortEmuHub432 a o z).1,i))=
      if actualPortEmuSign432 a then 0 else basisKet ((actualPortEmuHub432 a o z).1,i):=by
    apply PiLp.ext
    intro j
    rw [basis_act,actualPortEmuWingMatrix432]
    by_cases h:j=((actualPortEmuHub432 a o z).1,i) <;> by_cases l:a.a∈plusHalf <;>
      first | simp only [h];simp [actualPortEmuHub432,basis_apply,actualPortEmuSign432,h,l]
            | simp [h,l,actualPortEmuSign432,basis_apply]
    exact h
  unfold actualPortEmuHint432
  rw [actualPortEmuTint432,map_smul,map_sum]
  simp_rw [map_smul,he]
  split_ifs with u
  · simp
  · rfl

theorem actualPortEmuNacKey432(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(a:Cover×ActualPortEmuWingLight432):
    let v:=actualPortEmuNac432 o U t R a
    acts (tickA N) v.2=if v.1 then 0 else v.2:=by
  unfold actualPortEmuNac432
  dsimp only
  split_ifs with g
  · rw [map_neg,map_smul,actualPortEmuHinge432,if_pos g,smul_zero,neg_zero]
  · rw [map_smul,actualPortEmuHinge432,if_neg g]

theorem actualPortEmuHintNorm432(o:Site N)(z:Cover)(a:ActualPortEmuWingLight432)(U:Bkg (More N))(h:E):
    ‖actualPortEmuHint432 o z a U h‖=1:=by
  unfold actualPortEmuHint432
  rw [norm_smul,show ‖wind o z‖=1 from fee_norm _,one_mul,act_unit_norm]
  simp [basisKet]

theorem actualPortEmuDressedPathEndpoint432(o:Site N)(z:Cover)(a:ActualPortEmuWingLight432):
    stop (node o) (leap z a.ord)=node (actualPortEmuHub432 a o z).1.1:=
  leap_end N o z a.ord

theorem actualPortEmuWindReal432(o:Site N)(z:Cover):star (wind o z)=wind o z:=
  fee_real _

theorem actualPortEmuWindSquare432(o:Site N)(z:Cover):wind o z*wind o z=1:=
  fee_one _

theorem actualPortEmuGainSquare432(R:ℝ)(hR:0≤R):
    star (actualPortEmuGain432 R)*actualPortEmuGain432 R=(R:ℂ)^3:=by
  unfold actualPortEmuGain432
  norm_cast
  rw [show star (↑(Real.sqrt (R^3)):ℂ)=(↑(Real.sqrt (R^3)):ℂ) by simp,←sq,←Complex.ofReal_pow,
    Real.sq_sqrt (by positivity)]

/-- The literal source ket expanded over the physical endpoint site/spin
and the actual transported matter matrix. This retains gain and AP wind. -/
def actualPortEmuEndpointKet432(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (a:Cover×ActualPortEmuWingLight432):Ket (Single N):=
  actualPortEmuGain432 R • (wind o a.1 •
    ∑ i:Slot,(matter (actualPortEmuStem432 o a.1 a.2 U t)).val i a.2.x •
      basisKet ((actualPortEmuHub432 a.2 o a.1).1,i))

/-- The exact original sigma-coordinate source: upper uses coefficientwise
conjugation, lower uses the same actual charge rotation J; the stored old
minus sign is undone once, not twice. -/
def actualPortEmuSigmaEndpoint432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (a:Cover×ActualPortEmuWingLight432):Single N→ℂ:=
  if actualPortEmuSign432 a.2 then
    actualPortMarkedLowerReaderSource432 J (actualPortEmuEndpointKet432 o U t R a)
  else actualPortMarkedUpperReaderSource432 (actualPortEmuEndpointKet432 o U t R a)

theorem actualPortEmuSigmaEndpointExact432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (a:Cover×ActualPortEmuWingLight432):
    actualPortSignedReaderVector432 J (actualPortEmuNac432 o U t R a)=
      actualPortEmuSigmaEndpoint432 J o U t R a:=by
  unfold actualPortSignedReaderVector432 actualPortSignedReaderUnsign432 actualPortOldReaderVector432
  unfold actualPortEmuNac432 actualPortEmuSigmaEndpoint432 actualPortEmuEndpointKet432
  simp only [actualPortEmuHintExactColor432]
  split_ifs <;> simp_all

end
end Paper
#print axioms Paper.actualPortEmuTint432
#print axioms Paper.actualPortEmuHintExactColor432
#print axioms Paper.actualPortEmuWingMatrix432
#print axioms Paper.actualPortEmuHinge432
#print axioms Paper.actualPortEmuNacKey432
#print axioms Paper.actualPortEmuHintNorm432

#print axioms Paper.actualPortEmuSigmaEndpointExact432

#print axioms Paper.actualPortEmuDressedPathEndpoint432
#print axioms Paper.actualPortEmuWindReal432
#print axioms Paper.actualPortEmuWindSquare432
#print axioms Paper.actualPortEmuGainSquare432
