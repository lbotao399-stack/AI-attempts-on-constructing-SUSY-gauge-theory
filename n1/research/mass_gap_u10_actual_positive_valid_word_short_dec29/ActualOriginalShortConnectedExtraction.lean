import XuGap.ActualOriginalOddShortCumulant
noncomputable section
open scoped BigOperators
namespace XuGap
/-- Exact original Short §3 marked exponential coefficient extraction for
four fixed odd labels. The six actual pair subwords use three ordered
partition pairs; no singleton/odd scalar. The pair blocks are EVEN,
so exchanging blocks keeps ordering sign and 2! cancels. -/
theorem actualOriginalShortConnectedExtraction (phys C4 W4:ℂ)
    (c q W:Fin 6→ℂ) (sgn:Fin 3→ℂ)
    (hW:∀ j,W j=q j-c j)
    (hW4:W4=phys-C4-(
        ∑ i:Fin 3,sgn i*(c (⟨2*i.val,by omega⟩:Fin 6)*q (⟨2*i.val+1,by omega⟩:Fin 6)+
          c (⟨2*i.val+1,by omega⟩:Fin 6)*q (⟨2*i.val,by omega⟩:Fin 6)))+
        (∑ i:Fin 3,sgn i*c (⟨2*i.val,by omega⟩:Fin 6)*c (⟨2*i.val+1,by omega⟩:Fin 6))):
    phys-(C4+∑ i:Fin 3,sgn i*c (⟨2*i.val,by omega⟩:Fin 6)*c (⟨2*i.val+1,by omega⟩:Fin 6))=
      W4+∑ i:Fin 3,sgn i*(c (⟨2*i.val,by omega⟩:Fin 6)*W (⟨2*i.val+1,by omega⟩:Fin 6)+
        c (⟨2*i.val+1,by omega⟩:Fin 6)*W (⟨2*i.val,by omega⟩:Fin 6)):=by
  rw [hW4]
  simp_rw [hW]
  have hh: (∑ i:Fin 3,sgn i*(c (⟨2*i.val,by omega⟩:Fin 6)*(q (⟨2*i.val+1,by omega⟩:Fin 6)-c (⟨2*i.val+1,by omega⟩:Fin 6))+
        c (⟨2*i.val+1,by omega⟩:Fin 6)*(q (⟨2*i.val,by omega⟩:Fin 6)-c (⟨2*i.val,by omega⟩:Fin 6))))=
      (∑ i:Fin 3,sgn i*(c (⟨2*i.val,by omega⟩:Fin 6)*q (⟨2*i.val+1,by omega⟩:Fin 6)+
        c (⟨2*i.val+1,by omega⟩:Fin 6)*q (⟨2*i.val,by omega⟩:Fin 6)))-
      (∑ i:Fin 3,2*(sgn i*c (⟨2*i.val,by omega⟩:Fin 6)*c (⟨2*i.val+1,by omega⟩:Fin 6))):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hh,←Finset.mul_sum]
  ring
/-- Use actual one-cell chessboard bounds for full W4 AND the six
literal proper pair subwords. This recovers original (11) locally,
rather than assuming an independently fitted connected moment. -/
theorem actualOriginalShortConnectedExtraction_bound
    (phys C4 W4:ℂ) (c q W:Fin 6→ℂ) (sgn:Fin 3→ℂ)
    (R κ2 κ4:ℝ) (hR:0≤R)
    (hc:∀ j,‖c j‖≤R) (hw:∀ j,‖W j‖≤κ2) (hW4b:‖W4‖≤κ4)
    (hsgn:∀ i,‖sgn i‖≤1)
    (hW:∀ j,W j=q j-c j)
    (hW4:W4=phys-C4-(
        ∑ i:Fin 3,sgn i*(c (⟨2*i.val,by omega⟩:Fin 6)*q (⟨2*i.val+1,by omega⟩:Fin 6)+
          c (⟨2*i.val+1,by omega⟩:Fin 6)*q (⟨2*i.val,by omega⟩:Fin 6)))+
        (∑ i:Fin 3,sgn i*c (⟨2*i.val,by omega⟩:Fin 6)*c (⟨2*i.val+1,by omega⟩:Fin 6))):
    ‖phys-(C4+∑ i:Fin 3,sgn i*c (⟨2*i.val,by omega⟩:Fin 6)*c (⟨2*i.val+1,by omega⟩:Fin 6))‖≤κ4+6*R*κ2:=by
  rw [actualOriginalShortConnectedExtraction phys C4 W4 c q W sgn hW hW4]
  refine (norm_add_le _ _).trans (add_le_add hW4b ?_)
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑ _i:Fin 3,2*R*κ2:=by
      apply Finset.sum_le_sum
      intro i _
      let j:Fin 6:=⟨2*i.val,by omega⟩
      let k:Fin 6:=⟨2*i.val+1,by omega⟩
      change ‖sgn i*(c j*W k+c k*W j)‖≤2*R*κ2
      rw [norm_mul]
      calc
        _≤1*‖c j*W k+c k*W j‖:=mul_le_mul_of_nonneg_right (hsgn i) (norm_nonneg _)
        _≤1*(‖c j*W k‖+‖c k*W j‖):=mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_one
        _≤1*(R*κ2+R*κ2):=by
          simp only [one_mul,norm_mul]
          exact add_le_add (mul_le_mul (hc j) (hw k) (norm_nonneg _) hR)
            (mul_le_mul (hc k) (hw j) (norm_nonneg _) hR)
        _=2*R*κ2:=by ring
    _=6*R*κ2:=by simp;ring
#print axioms actualOriginalShortConnectedExtraction
#print axioms actualOriginalShortConnectedExtraction_bound
end XuGap
