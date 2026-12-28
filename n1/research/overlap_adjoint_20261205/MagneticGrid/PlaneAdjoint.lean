import PlaneEnergy

/-!
# Opposite entries on the two commuting factors
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {L M : ℕ}
  (p : Orbit ι L) (q : Orbit κ M)

theorem falling_inner (v w : Line ι) : ⟪falling p v,w⟫_ℂ = ⟪v,rising p w⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [falling,rising,put_eval,RCLike.inner_apply',Complex.star_def,map_add,map_sub,
    map_mul,map_div₀,map_ofNat,Complex.conj_ofReal,add_mul,mul_add,Finset.sum_add_distrib]
  congr 1
  · simp only [sub_div,sub_mul,mul_sub,Finset.sum_sub_distrib]
    congr 1
    · rw [← Equiv.sum_comp p.forward (fun i => starRingEnd ℂ (v i) * (w (p.forward.symm i) / 2))]
      apply sum_congr rfl
      intro i _
      rw [Equiv.symm_apply_apply]
      ring
    · rw [← Equiv.sum_comp p.forward.symm (fun i => starRingEnd ℂ (v i) * (w (p.forward i) / 2))]
      apply sum_congr rfl
      intro i _
      rw [Equiv.apply_symm_apply]
      ring
  · apply sum_congr rfl
    intro i _
    ring

theorem xForm_inner (b : Bool) (u v : Line ι) :
    ⟪xForm p b u,v⟫_ℂ = ⟪u,xForm p (!b) v⟫_ℂ := by
  cases b
  · exact falling_inner p u v
  · have t := congrArg (starRingEnd ℂ) (falling_inner p v u).symm
    rw [inner_conj_symm,inner_conj_symm] at t
    exact t

def firstPlane (b : Bool) (u : Line (ι × κ)) : Line (ι × κ) :=
  asSite.symm fun x => xForm p b (col u x.2) x.1

def secondPlane (c : Bool) (u : Line (ι × κ)) : Line (ι × κ) :=
  asSite.symm fun x => xForm q c (row u x.1) x.2

theorem first_inner (b : Bool) (u v : Line (ι × κ)) :
    ⟪firstPlane p b u,v⟫_ℂ = ⟪u,firstPlane p (!b) v⟫_ℂ := by
  rw [product_inner_cols,product_inner_cols]
  apply sum_congr rfl
  intro j _
  exact xForm_inner p b (col u j) (col v j)

theorem second_inner (b : Bool) (u v : Line (ι × κ)) :
    ⟪secondPlane q b u,v⟫_ℂ = ⟪u,secondPlane q (!b) v⟫_ℂ := by
  rw [product_inner_rows,product_inner_rows]
  apply sum_congr rfl
  intro i _
  exact xForm_inner q b (row u i) (row v i)

theorem planes_commute (b c : Bool) (u : Line (ι × κ)) :
    firstPlane p b (secondPlane q c u) = secondPlane q c (firstPlane p b u) := by
  apply PiLp.ext
  intro x
  cases b <;> cases c <;>
    simp only [firstPlane,secondPlane,xForm,Bool.false_eq_true,↓reduceIte,
      falling,rising,col,row,put_eval] <;> ring

theorem planes_cross (b c : Bool) (u v : Line (ι × κ)) :
    ⟪firstPlane p b u,secondPlane q c v⟫_ℂ =
      ⟪secondPlane q (!c) u,firstPlane p (!b) v⟫_ℂ := by
  rw [first_inner,planes_commute,second_inner,Bool.not_not]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.falling_inner
#print axioms XuGap.MagneticGrid.xForm_inner
#print axioms XuGap.MagneticGrid.first_inner
#print axioms XuGap.MagneticGrid.second_inner
#print axioms XuGap.MagneticGrid.planes_commute
#print axioms XuGap.MagneticGrid.planes_cross
