import XuGap.ActualRepairInstructionCycleWeight948
import XuGap.ActualSU2HaarU01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fintype.Pi

/-! Literal right-hand (118.4) instruction raw sample and original
independent Haar frames / continuous site priorities. C is the
finitely many ACTUAL displacement/cycle pairs, len their true periods;
Aux the actual augmented torus marks, G the signed-permutation ×
charge-bit group, X the physical site roster. The deterministic
quotient/window/repair read is not replaced by uniform proper
colouring. The complete record can be retained by signed observers. -/
noncomputable section
namespace XuGap.ActualRepairInstructionJoint948
open MeasureTheory
open scoped BigOperators
open XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualSU2HaarU01 (SU2 haar)

variable {C Aux G X:Type*}[Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux][Fintype G][Fintype X]

abbrev Colours (len:C→ℕ):Type _ := (c:C)→Fin (len c)→Fin 4

def colourWeight (len:C→ℕ)(q:Colours len):ℝ:=
  ∏ c,cycleProbability (len c) (q c)

def markPointWeight (_g:G):ℝ:=(Fintype.card G:ℝ)⁻¹

def markWeight (m:Aux→G):ℝ:=
  ∏ z :Aux,markPointWeight (m z)

theorem colour_weight_unit (len:C→ℕ)(h:∀ c,cycleTotal (len c)≠0):
    ∑ q:Colours len,colourWeight len q=1:=by
  unfold colourWeight
  rw [←Fintype.prod_sum]
  simp_rw [cycle_probability_unit _ (h _),Finset.prod_const_one]

theorem mark_weight_unit [Nonempty G]:
    ∑ m:Aux→G,markWeight m=1:=by
  unfold markWeight
  rw [←Fintype.prod_sum]
  have hc : (Fintype.card G:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have h:∑ a:G,markPointWeight a=1:=by
    unfold markPointWeight
    simp [hc]
  simp_rw [h,Finset.prod_const_one]

def priorities : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)
instance : IsProbabilityMeasure priorities := ⟨by simp [priorities, Real.volume_Icc]⟩

/-- Same full colour/mark/frame/priority arguments retained in F.
Physical deterministic whole-record repair is applied to these
arguments at the actual held field; only unused fields integrate one. -/
def repairAuxRead (len:C→ℕ)
    (F:Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→ℂ):ℂ:=
  ∑ q:Colours len,∑ m:Aux→G,
    (∫ g:X→SU2,∫ t:X→ℝ,F q m g t
      ∂(Measure.pi fun _ :X=>priorities)
      ∂(Measure.pi fun _ :X=>haar))*
      (colourWeight len q:ℂ)*(markWeight m:ℂ)

theorem repair_aux_unit [Nonempty G] (len:C→ℕ)
    (h:∀ c,cycleTotal (len c)≠0):
    repairAuxRead (Aux:=Aux) (G:=G) (X:=X) len (fun _ _ _ _=>1)=1:=by
  unfold repairAuxRead
  simp only [integral_const,measureReal_univ_eq_one,one_smul,one_mul]
  have ht:(∑ m:Aux→G,(markWeight m:ℂ))=1:=by
    exact_mod_cast mark_weight_unit (Aux:=Aux) (G:=G)
  have hq:(∑ q:Colours len,(colourWeight len q:ℂ))=1:=by
    exact_mod_cast colour_weight_unit len h
  simp_rw [←Finset.mul_sum,ht,mul_one]
  exact hq

end XuGap.ActualRepairInstructionJoint948
end
#print axioms XuGap.ActualRepairInstructionJoint948.colour_weight_unit
#print axioms XuGap.ActualRepairInstructionJoint948.mark_weight_unit
#print axioms XuGap.ActualRepairInstructionJoint948.repair_aux_unit
