import TargetBareCloverPhysicalRadialThin432
import TargetBareCloverLiteralLowReference432
import Step05ActualNativeFirstSpinPrincipalAlternating432
import Mathlib.Analysis.Complex.RealDeriv

/-! Original first protected principal free columns before numerical
interacting errors: the SAME old physical particle/hole ends act in
the complementary literal Paper spin frame, all six actual color
singlet pair polynomials retained. The actual fine radial curvature
test contributes -1/(8L²). No interacting generated T_* or selected
finite column fitting is asserted here. -/
namespace TargetBareClover
open TargetReconstruction Paper TargetLabelMotion TargetFree
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Matrix Complex
noncomputable section

variable (s:ActualOrdinaryHistoryStep) (tail:List ActualOrdinaryHistoryStep)
variable (hm:1≤s.J-1)(hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))
variable (hodd:∀x∈s::tail,x.L%2=1)

def actualFirstCombinedEnd (r:HistAlias s.L) (i j:Fin 4) : ℂ :=
  actualOldOrdinaryHistoryCellEpLiteral432 s tail 0 i (r,j) +
  actualOldOrdinaryHistoryCellEhLiteral432 s tail 0 (r,j) i

include hm hAd hodd in
theorem actualFirstCombinedEnd_apply (r:HistAlias s.L) (i j:Fin 4) :
    actualFirstCombinedEnd s tail r i j =
      if j=i then actualFirstSpinPhysicalConstant432 s else 0 := by
  exact actualFirstCombinedPhysicalEndRead432 s tail hm hAd hodd r i j

def actualFirstOpenLetter (r:HistAlias s.L)(i:Fin 4)(a:Fin 3) : Gluinos :=
  ∑ j:Fin 4, actualFirstCombinedEnd s tail r i j • bareGluino (0,j,a)

include hm hAd hodd in
theorem actualFirstOpenLetter_apply (r:HistAlias s.L)(i:Fin 4)(a:Fin 3) :
    actualFirstOpenLetter s tail r i a =
      actualFirstSpinPhysicalConstant432 s • bareGluino (0,i,a) := by
  unfold actualFirstOpenLetter
  simp_rw [actualFirstCombinedEnd_apply s tail hm hAd hodd]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [hj]
  · simp

def actualFirstOpenPair (r:HistAlias s.L)(p:Plane) : Gluinos :=
  ∑ a:Fin 3, actualFirstOpenLetter s tail r p.val.1 a *
    actualFirstOpenLetter s tail r p.val.2 a

include hm hAd hodd in
theorem actualFirstOpenPair_apply (r:HistAlias s.L)(p:Plane)(U:Links) :
    actualFirstOpenPair s tail r p =
      (actualFirstSpinPhysicalConstant432 s)^2 • evaluate U (spinPair p) := by
  unfold actualFirstOpenPair
  simp only [actualFirstOpenLetter_apply s tail hm hAd hodd,smul_mul_smul_comm,←pow_two,
    spinPair,map_sum,map_mul,read_letter,Finset.smul_sum]

include hm hAd hodd in
theorem actualFirstOpenPairScale (r:HistAlias s.L)(p:Plane)(U:Links) :
    actualFirstOpenPair s tail r p = ((s.L:ℂ)^3)⁻¹ • evaluate U (spinPair p) := by
  rw [actualFirstOpenPair_apply s tail hm hAd hodd,
    actualFirstSpinPhysicalConstantSq432 s]

def actualFirstRadialOpenStrength (r:HistAlias s.L)(i j k l β:Fin 4)(t:ℝ) : Gluinos :=
  ∑ a:Fin 3, clover (radialLinks i j (rawFirstRadialAngle s.L t)) k l a •
    actualFirstOpenLetter s tail r β a

include hm hAd hodd in
theorem actualFirstRadialOpenStrengthRead (r:HistAlias s.L)
    (i j k l α β:Fin 4)(t:ℝ) :
    first α 2 (actualFirstRadialOpenStrength s tail r i j k l β t) =
      if α=β then actualFirstSpinPhysicalConstant432 s *
        clover (radialLinks i j (rawFirstRadialAngle s.L t)) k l 2 else 0 := by
  unfold actualFirstRadialOpenStrength
  simp only [actualFirstOpenLetter_apply s tail hm hAd hodd,map_sum,map_smul,smul_smul,
    smul_eq_mul,as_psi,first_psi]
  by_cases h:α=β
  · subst β
    rw [if_pos rfl,Finset.sum_eq_single 2]
    · simp [mul_comm]
    · intro a _ ha;simp [ha]
    · simp
  · simp [h,Ne.symm h]

include hm hAd hodd in
theorem actualFirstRadialOpenStrengthDerivative (r:HistAlias s.L)
    {i j k l:Fin 4}(ij:i<j)(kl:k<l)(α β:Fin 4) :
    HasDerivAt (fun t : ℝ => first α 2
      (actualFirstRadialOpenStrength s tail r i j k l β t))
      (if α=β ∧ k=i ∧ l=j then actualFirstSpinPhysicalConstant432 s *
        ((-(1/(8*(s.L:ℝ)^2)):ℝ):ℂ) else 0) 0 := by
  simp only [actualFirstRadialOpenStrengthRead s tail hm hAd hodd]
  by_cases e:α=β
  · subst β
    simp only [if_pos rfl,true_and]
    have hA:HasDerivAt (rawFirstRadialAngle s.L) (-(1/(8*(s.L:ℝ)^2))) 0:=by
      have he:rawFirstRadialAngle s.L=(fun t:ℝ=> (-(1/(8*(s.L:ℝ)^2)))*t) := by
        funext t
        unfold rawFirstRadialAngle
        ring
      rw [he]
      simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (-(1/(8*(s.L:ℝ)^2)))
    simp_rw [radialClover]
    have h0:rawFirstRadialAngle s.L 0=0:=by simp [rawFirstRadialAngle]
    have hh : HasDerivAt (fun t:ℝ=> (Real.sin (rawFirstRadialAngle s.L t*radialPlane i j k l):ℂ))
        (((-(1/(8*(s.L:ℝ)^2)))*radialPlane i j k l:ℝ):ℂ) 0 := by
      simpa only [h0,zero_mul,Real.cos_zero,one_mul] using
        ((hA.mul_const (radialPlane i j k l)).sin).ofReal_comp
    have hhh:=hh.const_mul (actualFirstSpinPhysicalConstant432 s)
    have hp:=radialPlane_oriented ij kl
    by_cases ek:k=i ∧ l=j
    · simpa only [hp,if_pos ek,if_true,mul_one] using hhh
    · simpa only [hp,if_neg ek,if_true,mul_zero,Complex.ofReal_zero] using hhh
  · simp only [e,false_and,if_false]
    exact hasDerivAt_const (0:ℝ) (0:ℂ)

end
end TargetBareClover
#print axioms TargetBareClover.actualFirstOpenPairScale
#print axioms TargetBareClover.actualFirstRadialOpenStrengthDerivative
