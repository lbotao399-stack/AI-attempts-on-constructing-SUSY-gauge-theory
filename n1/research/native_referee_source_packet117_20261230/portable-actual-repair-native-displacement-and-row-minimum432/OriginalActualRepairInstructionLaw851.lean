import OriginalActualRepairDisplacementColorLaw851
import OriginalActualRepairTagDraw851
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Complete physical auxiliary instruction array on the actual
native torus: one independent insertion field per bounded nonzero
displacement, all its actual coset cycles, and independent uniform
group-valued marks on the scaled torus. The law is finite and
normalizes once. Its support supplies proper displacement colors;
the nearby distinct record theorem no longer needs an externally
supplied proper-color array. Not the interacting physical measure. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851 ActualRepairColorWord851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

abbrev DisplacementFields (R:ℕ):=
  (v:RecordDisplacement R)→CycleColors (n:=n) v.val.val

def allDisplacementLaw (R:ℕ)(a:DisplacementFields (n:=n) R):ℝ:=
  ∏ v:RecordDisplacement R,cycleProductLaw v.val.val (a v)

set_option maxHeartbeats 1500000 in theorem allDisplacementMass (R:ℕ)(hn:2*R<n):
    ∑ a:DisplacementFields (n:=n) R,allDisplacementLaw R a=1:=by
  unfold allDisplacementLaw
  rw [←Fintype.prod_sum]
  have h(v:RecordDisplacement R):∑ a:CycleColors (n:=n) v.val.val,cycleProductLaw v.val.val a=1:=by
    have hzero:nativeDisplacement (n:=n) v.val.val≠0:=nativeDisplacementNeZero (n:=n) v.val.val R v.property v.val.property hn
    exact actualCycleProductMass (n:=n) v.val.val hzero
  simp [h]

theorem cycleProductNonnegative (v:Index)(a:CycleColors (n:=n) v):0≤cycleProductLaw v a:=by
  unfold cycleProductLaw
  exact Finset.prod_nonneg (fun _ _=>cycLawNonnegative _ _)

theorem positiveDisplacementField (R:ℕ)(a:DisplacementFields (n:=n) R)(ha:0<allDisplacementLaw R a)
    (v:RecordDisplacement R):0<cycleProductLaw v.val.val (a v):=by
  by_contra! hn
  have hz:cycleProductLaw v.val.val (a v)=0:=le_antisymm hn (cycleProductNonnegative _ _)
  have hh:allDisplacementLaw R a=0:=by
    unfold allDisplacementLaw
    exact Finset.prod_eq_zero (Finset.mem_univ v) hz
  rw [hh] at ha
  exact lt_irrefl _ ha

def actualColorLift (R:ℕ)(a:DisplacementFields (n:=n) R)(v x:Index):Color:=by
  classical
  exact if h:(∀j,|v j|≤(R:ℤ)) ∧ v≠0 then actualCycleColor v (a ⟨⟨v,h.1⟩,h.2⟩) (nativeDisplacement x) else 0

theorem physicalLiftProper (R:ℕ)(a:DisplacementFields (n:=n) R)(ha:0<allDisplacementLaw R a)
    (v x:Index)(hbound:∀j,|v j|≤(R:ℤ))(hv:v≠0):
    actualColorLift R a v x≠actualColorLift R a v (x+v):=by
  unfold actualColorLift
  rw [dif_pos ⟨hbound,hv⟩,dif_pos ⟨hbound,hv⟩]
  have he:nativeDisplacement (n:=n) (x+v)=torusShift (nativeDisplacement x) v:=by
    funext j
    simp [nativeDisplacement,torusShift,Pi.add_apply,Int.cast_add]
  rw [he]
  exact actualPhysicalProperShift v _ (positiveDisplacementField R a ha ⟨⟨v,hbound⟩,hv⟩) _

abbrev ScaledMarks (n:ℕ)(G:Type):=Site (384*n)→G

def scaledMarkLaw (n:ℕ)[NeZero n]{G:Type}[Fintype G](_a:ScaledMarks n G):ℝ:=
  ∏ _x:Site (384*n),(Fintype.card G:ℝ)⁻¹

def instructionLaw (R:ℕ){G:Type}[Fintype G]
    (a:DisplacementFields (n:=n) R×ScaledMarks n G):ℝ:=
  allDisplacementLaw R a.1*scaledMarkLaw n a.2

theorem scaledMarkMass {G:Type}[Fintype G][Nonempty G]:
    ∑ a:ScaledMarks n G,scaledMarkLaw n a=1:=by
  unfold scaledMarkLaw
  rw [←Fintype.prod_sum (fun _x:Site (384*n)=>fun _g:G=>(Fintype.card G:ℝ)⁻¹)]
  have hc:(Fintype.card G:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  simp [nsmul_eq_mul,hc]

theorem instructionMass (R:ℕ)(hn:2*R<n){G:Type}[Fintype G][Nonempty G]:
    ∑ a:DisplacementFields (n:=n) R×ScaledMarks n G,instructionLaw R a=1:=by
  unfold instructionLaw
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum,scaledMarkMass,mul_one]
  exact allDisplacementMass R hn

def actualAuxLift {G:Type}(a:ScaledMarks n G)(z:Index):G:=
  a (nativeDisplacement (n:=384*n) z)

theorem positiveInstructionProper (R:ℕ){G:Type}[Fintype G]
    (a:DisplacementFields (n:=n) R×ScaledMarks n G)(ha : 0 < instructionLaw R a)
    (v x:Index)(hbound:∀j,|v j|≤(R:ℤ))(hv:v≠0):
    actualColorLift R a.1 v x≠actualColorLift R a.1 v (x+v):=by
  have hmark:0≤scaledMarkLaw n a.2:=by unfold scaledMarkLaw;positivity
  have hpos:0<allDisplacementLaw R a.1:=by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hmark)) ha
  exact physicalLiftProper R a.1 hpos v x hbound hv

end
end XuGap.ActualRepairInstructionOrbit851
#print axioms XuGap.ActualRepairInstructionOrbit851.allDisplacementMass
#print axioms XuGap.ActualRepairInstructionOrbit851.physicalLiftProper
#print axioms XuGap.ActualRepairInstructionOrbit851.scaledMarkMass
#print axioms XuGap.ActualRepairInstructionOrbit851.instructionMass
#print axioms XuGap.ActualRepairInstructionOrbit851.positiveInstructionProper
