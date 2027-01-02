import Paper.Marginal
import Paper.GluinoGap
import Paper.DoubleIntegral
import Paper.Wilson

/-! # A flat, positive gauge fibre with a zero fermion vacuum

Use the same hyperplanes as the boundary signs. Conjugation by
i σ₃ cancels the minus sign for two colors and leaves it in the third. -/

namespace Paper.FlatMode
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

/-- One commuting holonomy across each of the four cuts. -/
def links : GaugeField N := fun e =>
  if e.1 e.2 = cut e.2 then arc 2 (Real.pi/2) else 1

lemma flat (x : Lattice N) (i j : Fin 4) : plaquette (links cut) x i j = 1 := by
  by_cases e : i = j
  · subst j; simp [plaquette]
  simp only [plaquette,links,Pi.add_apply,step_other e,step_other (Ne.symm e),add_zero]
  split_ifs <;> group

lemma regular : Regular (links cut) := by
  intro x i j _
  simp [flat,adjoint_one]

/-- Realize these holonomies on the actual fine grid. -/
theorem lift : fermionLinks (links (fineSite cut)) = links cut := by
  funext ⟨x,i⟩
  have eq : fineSite x i = fineSite cut i ↔ x i = cut i := by
    constructor
    · intro h
      have q : fineSite (N:=N) (fun _ => x i) = fineSite (fun _ => cut i) := funext fun _ => h
      exact congrFun (site_injective q) i
    · intro h; simp [fineSite,h]
  have ne : (fineSite x+unitStep i : Lattice (N*2)) i ≠ fineSite cut i := by
    intro h
    apply site_odd (fun _ => cut i : Lattice N) (fun j => if j=i then x i else cut i) i
    funext j
    by_cases e : j=i
    · subst j; simpa only [Pi.add_apply,fineSite,ite_true,↓reduceIte] using h
    simp only [Pi.add_apply,step_other (Ne.symm e),add_zero,fineSite,if_neg e]
  simp only [fermionLinks,links,eq,if_neg ne,mul_one]

theorem positive (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    0 < Retained.density (wilsonFamily N β hc) (links cut) := by
  apply (Retained.positive_iff _ _).mpr
  refine ⟨_,lift cut,?_⟩
  change 0 < wilsonWeight β c (links (fineSite cut))
  apply Finset.prod_pos
  intro p _
  rw [flat]
  split
  · exact mul_pos (Real.exp_pos _) hc.one
  exact one_pos

set_option maxHeartbeats 800000 in
lemma color : adjoint (arc 2 (Real.pi/2)) =
    diagonal (fun i : Fin 3 => if i=2 then (1:ℂ) else -1) := by
  have q : (arc 2 (Real.pi/2)).val = !![Complex.I,0;0,-Complex.I] := by
    rw [arc]
    change (Real.cos (Real.pi/2):ℂ) • 1 + _ • pauli 2 = _
    simp only [Real.cos_pi_div_two,Real.sin_pi_div_two,Complex.ofReal_zero,Complex.ofReal_one,
      zero_smul,zero_add,mul_one,show pauli 2=!![(1:ℂ),0;0,-1] by rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  ext i j
  simp only [adjoint,of_apply,q,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply]
  fin_cases i <;> fin_cases j <;>
    simp [pauli,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide] <;>
    ring_nf

theorem translation (i : Fin 4) (v : Component N → ℂ) (x s a) :
    (hopping cut (links cut) i *ᵥ v) (x,s,a) =
      (if a=2 ∧ x i=cut i then -1 else 1) * v (x+unitStep i,s,a) := by
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (x+unitStep i,s,a)]
  · by_cases h : x i = cut i <;> by_cases k : a=2 <;>
      simp [hopping,links,h,k,color,adjoint_one]
  · rintro ⟨y,t,b⟩ _ hn
    by_cases h : x+unitStep i=y
    · subst y
      by_cases k : s=t
      · subst t
        have ne : a≠b := by rintro rfl; exact hn rfl
        by_cases m : x i = cut i <;> simp [hopping,links,m,color,adjoint_one,ne]
      simp [hopping,k]
    simp [hopping,h]
  simp

end
end Paper.FlatMode
