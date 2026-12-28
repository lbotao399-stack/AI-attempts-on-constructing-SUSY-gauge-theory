import XuGap.ChartTranslation
import XuGap.TensorDistance

/-!
# The translation symbol in an arbitrary physical direction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {e : GapScale} {Q R : ℝ → H →L[ℂ] H}
    {D F : ℝ → H →L[ℂ] H} {p q : Bool}

def vectorSymbol (v : Momentum) (d : ℝ) (p : FourMomentum) :=
  ∑ j, (v j : ℂ) * momentumSymbol j d p

def JointSpectrum.vectorMoment (S : JointSpectrum H) (v : Momentum) (d : ℝ) :=
  ∑ j, (v j : ℂ) • S.axisMoment j d

theorem JointSpectrum.vector_read (S : JointSpectrum H) (v : Momentum) (d : ℝ) :
    ReadsSymbol S (S.vectorMoment v d) (vectorSymbol v d) := by
  have h (j : Fin 4) : ReadsSymbol S ((v j : ℂ) • S.axisMoment j d)
      (fun p => (v j : ℂ) * momentumSymbol j d p) :=
    ReadsSymbol.smul ⟨momentum_bounded j d,rfl⟩ _
  unfold vectorSymbol
  simp only [JointSpectrum.vectorMoment,Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem vector_direction (v : Momentum) (d : ℝ) :
    DirectionSymbol d ((1:ℝ) • v) (vectorSymbol v d) := by
  have h (j : Fin 4) := (momentum_bounded j d).scale (v j : ℂ)
  constructor
  · unfold vectorSymbol
    simp only [Fin.sum_univ_four]
    exact (((h 0).plus (h 1)).plus (h 2)).plus (h 3)
  intro p hp
  have hm (j : Fin 4) := (axis_symbol j d).2 p hp
  simp only [one_smul] at hm ⊢
  calc
    _ = (↑⟪jointVector p,∑ j, v j • axis j⟫_ℝ : ℂ) * energySymbol d p := by
      simp only [vectorSymbol,hm,inner_sum,real_inner_smul_right,Complex.ofReal_sum,
        Complex.ofReal_mul,Finset.sum_mul,mul_assoc]
    _ = _ := by rw [sum_axes]

theorem JointSpectrum.vector_start (S : JointSpectrum H) {A : H →L[ℂ] H} {d : ℝ}
    (h : compressed (S.cut d) A = A) (v : Momentum) :
    HasDerivAt (fun r : ℝ => S.transport (r • v) A)
      (translationAction (S.vectorMoment v d) A) 0 := by
  have h' := (vector_direction v d).derivative A S 0
  rw [HasLineDerivAt] at h'
  simp only [JointSpectrum.moving,zero_add,one_smul,S.transport_zero,h,
    (S.vector_read v d).2] at h'
  exact h'

#print axioms XuGap.JointSpectrum.vector_read
#print axioms XuGap.vector_direction
#print axioms XuGap.JointSpectrum.vector_start

end XuGap
