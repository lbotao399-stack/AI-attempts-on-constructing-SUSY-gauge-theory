import Paper.FlatKernel

/-! # The flat zeros are approached through nonsingular backgrounds

On any coordinate line the covariant translation is the identity
away from one cut, so a parallel section is constant along the line.
On the cut it is fixed by minus the adjoint holonomy. -/

namespace Paper.FlatMode
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

/-- Change the same holonomy on all four seams. -/
def torus (g : SU2) : GaugeField N := fun e => if e.1 e.2 = cut e.2 then g else 1

lemma torus_flat (g : SU2) (x : Lattice N) (i j : Fin 4) :
    plaquette (torus cut g) x i j = 1 := by
  by_cases e : i=j
  · subst j; simp [plaquette]
  simp only [torus,plaquette,Pi.add_apply,step_other e,step_other (Ne.symm e),add_zero]
  split_ifs <;> group

lemma torus_continuous : Continuous (torus cut) := by
  refine continuous_pi fun e => ?_
  simp only [torus]
  split_ifs <;> fun_prop

/-- A telescoping sum on a coordinate line restores the one missing edge. -/
lemma telescope (f : Lattice N → ℂ) (i : Fin 4) (h : ∀ y : Lattice N, y i≠cut i →
    f (y+unitStep i) = f y) (x : Lattice N) : f (x+unitStep i) = f x := by
  by_cases hx : x i = cut i
  · let a (r : ZMod N.val) : Lattice N := Function.update x i r
    have e (r) : a (r+1)=a r+unitStep i := by
      funext j
      by_cases q : j=i
      · subst j; simp [a,step_self]
      simp [a,q,step_other (Ne.symm q)]
    have b (r) : a r i=r := Function.update_self _ _ _
    have d : ∑ r, (f (a (r+1))-f (a r))=0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1:ZMod N.val)) (fun r => f (a r)))
    rw [Finset.sum_eq_single (x i)] at d
    · rw [e,show a (x i)=x from Function.update_eq_self i x] at d
      exact sub_eq_zero.mp d
    · intro r _ q
      rw [e,h _ (by rw [b,← hx]; exact q),sub_self]
    simp
  exact h x hx

theorem nonsingular (g : SU2) (h : (1+adjoint g).det ≠ 0) :
    (overlap cut (torus cut g)).det ≠ 0 := by
  intro d
  obtain ⟨v,nv,z⟩ := exists_mulVec_eq_zero_iff.mpr d
  have p := parallel cut _ (torus_flat cut g) v z
  have t (i s a y) :
      ((gluinoLink cut (torus cut g) (y,i)).val *ᵥ (fun b => v (y+unitStep i,s,b))) a =
        v (y,s,a) := by
    have q := hopping_apply cut (torus cut g) v i s y
    rw [p] at q
    exact (rotation_apply _ _ _).symm.trans
      (congrArg (fun u : EuclideanSpace ℂ (Fin 3) => u a) q.symm)
  have c (s a x y) : v (x,s,a)=v (y,s,a) := by
    refine all_sites (fun z => v (z,s,a)) (fun r i => telescope cut (fun z => v (z,s,a)) i ?_ r) x y
    intro z hz
    have u : (gluinoLink cut (torus cut g) (z,i)).val=1 := by
      simp [gluinoLink,torus,hz,adjoint_one]
    have q := t i s a z
    rwa [u,one_mulVec] at q
  apply nv
  funext ⟨x,s,a⟩
  rw [c s a x cut]
  have u : (gluinoLink cut (torus cut g) (cut,0)).val= -adjoint g := by
    simp only [gluinoLink,torus,if_true,neg_one_mul]
    rfl
  let w := fun b => v (cut,s,b)
  have k : (1+adjoint g) *ᵥ w=0 := by
    rw [add_mulVec,one_mulVec,add_eq_zero_iff_eq_neg]
    funext b
    have q := t 0 s b cut
    rw [u,show (fun i => v (cut+unitStep 0,s,i))=w from funext fun i => c s i _ _,neg_mulVec] at q
    exact q.symm
  have a' := mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  exact congrFun (a' (k.trans (mulVec_zero _).symm)) a

end
end Paper.FlatMode
