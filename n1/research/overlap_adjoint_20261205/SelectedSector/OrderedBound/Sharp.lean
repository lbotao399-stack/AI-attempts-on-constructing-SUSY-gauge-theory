import OrderedBound.Mark

/-! At full degree the prescribed word is the determinant of the ordered rows. For the coordinate frame both sides of the contraction estimate are one. -/
namespace XuGap.OrderedBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N k r : ℕ} (h : k + r*2 = N)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ)

theorem full (F : Matrix (Fin N) (Fin N) ℂ) :
    orderedWord N N A F = F.det := by
  have e : N + 0*2 = N := by simp
  have a (i : Fin N) : blocks e (.inl i) = i := Fin.ext (source_val e i)
  rw [read e,← det_transpose,det_apply]
  simp [sum,pairs,sources,a,divisor,Units.smul_def]

theorem coordinate :
    orderedWord N N A (1 : Matrix (Fin N) (Fin N) ℂ) = 1 ∧
    (∏ j, length ((1 : Matrix (Fin N) (Fin N) ℂ) j)) = 1 := by
  refine ⟨(full A 1).trans det_one,Finset.prod_eq_one (fun i _ => ?_)⟩
  have e : (1 : Matrix (Fin N) (Fin N) ℂ) i = Pi.single i 1 := by
    funext j
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [e,single]

end
end XuGap.OrderedBound
#print axioms XuGap.OrderedBound.full
#print axioms XuGap.OrderedBound.coordinate
