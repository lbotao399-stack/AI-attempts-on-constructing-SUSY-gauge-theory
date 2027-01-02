import MinorOverlap
import MinorDiagonal
import MinorSource
import PhysicalReading

/-! # Principal minor bounds in the orientation of the physical Berezin integral -/
namespace Paper.Occupied
open Matrix YM.CF YM.CF.Fock
open scoped MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section

theorem berezin_det_norm {n : Type*} [LinearOrder n] [Fintype n] {A : Op n}
    (ha : Aᵀ = -A) : ‖berezinOn (gaussianOn A)‖^2 = ‖A.det‖ := by
  have h := berezin_pf_norm ha [] (by simp)
  simp only [word,List.map_nil,List.prod_nil,mul_one,List.toFinset_nil,
    Finset.sdiff_empty] at h
  rw [h,← norm_pow,pf_square _ _ ha,volume]

theorem mass_integral_norm (N : ℕ+) : ‖massIntegral N‖ = 1 := by
  have h : ‖massIntegral N‖^2 = ‖det (onSpin (N:=N) chargeConj)‖ :=
    berezin_det_norm charge_transpose
  have e := charge_gram (1 : FieldOp N)
  rw [mul_one,star_one,one_mul] at e
  have h' := congrArg (fun X : FieldOp N => ‖det X‖) e
  rw [det_mul,star_eq_conjTranspose,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at h'
  have hd : ‖det (onSpin (N:=N) chargeConj)‖ = 1 := by
    nlinarith only [h',norm_nonneg (det (onSpin (N:=N) chargeConj))]
  rw [hd] at h
  nlinarith only [h,norm_nonneg (massIntegral N)]

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

theorem amplitude_minor (h : Regular U) (l : List (Component N)) :
    ‖amplitude cut U (word l)‖ = 0 ∨
    ∃ s : Finset (Component N), Fintype.card (Component N) - s.card = l.length ∧
      ‖amplitude cut U (word l)‖^4 ≤ (quant (star (overlap cut U) * overlap cut U) s s).re := by
  have hh := congrArg norm (physical_reading cut U h (word l))
  rw [norm_mul,mass_integral_norm,mul_one] at hh
  rw [hh]
  rcases berezin_minor (charge_overlap cut U h) l with hz | ⟨s,hs,hm⟩
  · exact Or.inl hz
  refine Or.inr ⟨s,hs,?_⟩
  have g := minor_diagonal (onSpin chargeConj * overlap cut U) s
  rw [charge_gram,← hm,← pow_mul] at g
  exact g

end
end Paper.Occupied
