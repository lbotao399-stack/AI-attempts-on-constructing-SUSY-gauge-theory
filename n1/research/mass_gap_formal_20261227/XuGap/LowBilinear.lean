import XuGap.PairMotion

/-!
# Bilinearity of each tested approximation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {e : GapScale} {Q R : ℝ → H →L[ℂ] H}
    {D F : ℝ → H →L[ℂ] H} {p q : Bool}

variable (S e) (n : ℕ) (K : ℝ)

theorem lowPair_add_left :
    lowPair S e (D+Q) F n K = lowPair S e D F n K + lowPair S e Q F n K := by
  simp only [lowPair,← transferCell_apply,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem lowPair_add_right :
    lowPair S e D (F+Q) n K = lowPair S e D F n K + lowPair S e D Q n K := by
  simp only [lowPair,← transferCell_apply,Pi.add_apply,map_add,add_mul,
    Finset.sum_add_distrib,mul_add]

theorem lowPair_scale_left (z : ℂ) :
    lowPair S e (z • D) F n K = z • lowPair S e D F n K := by
  simp only [lowPair,← transferCell_apply,Pi.smul_apply,map_smul,smul_mul_assoc,Finset.smul_sum]

theorem lowPair_scale_right (z : ℂ) :
    lowPair S e D (z • F) n K = z • lowPair S e D F n K := by
  simp only [lowPair,← transferCell_apply,Pi.smul_apply,map_smul,smul_mul_assoc,
    mul_smul_comm,← Finset.smul_sum]

theorem lowPair_congr
    (h : ∀ j : ℕ, D (1+(j:ℝ)) = Q (1+(j:ℝ)))
    (g : ∀ j : ℕ, F (1+(j:ℝ)) = R (1+(j:ℝ))) :
    lowPair S e D F n K = lowPair S e Q R n K := by
  simp only [lowPair,← transferCell_apply,h,g]

#print axioms XuGap.lowPair_add_left
#print axioms XuGap.lowPair_add_right
#print axioms XuGap.lowPair_scale_left
#print axioms XuGap.lowPair_scale_right
#print axioms XuGap.lowPair_congr

end XuGap
