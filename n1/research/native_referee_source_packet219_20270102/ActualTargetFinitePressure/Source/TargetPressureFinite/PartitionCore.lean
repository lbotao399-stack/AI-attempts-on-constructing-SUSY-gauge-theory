import Paper.Grassmann
import Paper.Pfaffian
namespace Paper
open Matrix Complex MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000
lemma gaussian_pfaffian {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] (e : ι × Bool ≃ n) (C D : Matrix n n ℂ)
    (hD : IsStarNormal D) (h : Dᵀ*C=C*D) : berezinOn (gaussianOn (C*D))*pfaffian e C=pfaffian e (C*D)*berezinOn (gaussianOn C) := by
  obtain ⟨p,hp⟩ := exists_sqrt D hD
  have a : C*D=(Polynomial.aeval D p)ᵀ*C*Polynomial.aeval D p := by
    rw [transpose_aeval,intertwine_aeval h,mul_assoc,hp]
  rw [a,← gaussian_subst,berezin_subst,pfaffian_congr]; exact mul_right_comm _ _ _
end
#print axioms gaussian_pfaffian
end Paper
