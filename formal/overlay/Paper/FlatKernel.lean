import Paper.FlatTransport
import Paper.Block

/-! # Identify every zero mode in the flat background

At zero curvature the difference estimate forces invariance under
each signed translation. Conversely any such vector is a zero mode,
by evaluating the Wilson sign on its two chiral components. -/

namespace Paper.FlatMode
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

lemma fixed {U : GaugeField N} (v : Component N → ℂ)
    (h : ∀ i, hopping cut U i *ᵥ v = v) : wilson cut U *ᵥ v = -v := by
  have s (i) : star (hopping cut U i) *ᵥ v = v := by
    conv_lhs => rhs; rw [← h i]
    rw [mulVec_mulVec,(hop_unitary cut U i).1,one_mulVec]
  have d : (1/2:ℝ) • (v+v)=v := by module
  rw [wilson,add_mulVec,neg_mulVec,one_mulVec,sum_mulVec']
  simp only [add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
    h,s,d,sub_self,smul_zero,mulVec_zero,add_zero,Finset.sum_const_zero]

theorem of_fixed {U : GaugeField N} (r : Regular U) (v : Component N → ℂ)
    (h : ∀ i, hopping cut U i *ᵥ v = v) : overlap cut U *ᵥ v = 0 := by
  have t (i) : hopping cut U i *ᵥ (onSpin gammaFive *ᵥ v) = onSpin gammaFive *ᵥ v := by
    rw [mulVec_mulVec,← spin_hop,← mulVec_mulVec,h]
  have e : hermitianWilson cut U *ᵥ (hermitianWilson cut U *ᵥ v)=(1:ℝ)^2 • v := by
    rw [hermitianWilson,← mulVec_mulVec,← mulVec_mulVec,fixed cut v h,
      mulVec_neg,mulVec_neg,fixed cut _ t,neg_neg,mulVec_mulVec,
      spin_mul,five_sq,spin_one,one_mulVec,one_pow,one_smul]
  have k := sign_mulVec _ (isHermitian_iff_isSelfAdjoint.mp (step02 cut U r).1) 1 one_pos _ e
  rw [overlap,smul_mulVec,add_mulVec,one_mulVec,← mulVec_mulVec,k,inv_one,one_smul,
    hermitianWilson,← mulVec_mulVec,fixed cut v h,mulVec_mulVec,spin_mul,five_sq,
    spin_one,one_mulVec,add_neg_cancel,smul_zero]

theorem fixed_iff (v : Component N → ℂ) :
    overlap cut (links cut) *ᵥ v = 0 ↔ ∀ i, hopping cut (links cut) i *ᵥ v = v := by
  exact ⟨parallel cut _ (flat cut) v,of_fixed cut (regular cut) v⟩

lemma all_sites (f : Lattice N → ℂ) (h : ∀ x i, f (x+unitStep i)=f x)
    (x y : Lattice N) : f x=f y := by
  have t (i : Fin 4) (n : ℕ) (z : Lattice N) : f (z+n • unitStep i)=f z := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,← add_assoc,h,ih]
  have u (S : Finset (Fin 4)) :
      f (y + ∑ i ∈ S, ((x-y) i).val • unitStep i)=f y := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [Finset.sum_insert hi,add_comm (_ • _),← add_assoc,t,ih]
  have e : ∑ i, ((x-y) i).val • (unitStep i : Lattice N) = x-y := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp [Pi.smul_apply,nsmul_eq_mul,step_self]
    · intro j _ hj
      simp [Pi.smul_apply,step_other hj]
    simp
  simpa only [e,add_sub_cancel] using u Finset.univ

/-- The third color vanishes and each of the other eight components
is independent of the site. This works for any positive side. -/
theorem kernel (v : Component N → ℂ) :
    overlap cut (links cut) *ᵥ v = 0 ↔
    (∀ x s, v (x,s,2)=0) ∧ (∀ x y s a, v (x,s,a) = v (y,s,a)) := by
  rw [fixed_iff]
  have proj : (∀ i, hopping cut (links cut) i *ᵥ v = v) → ∀ x s, v (x,s,2) = 0 := by
    intro k
    let w : Component N → ℂ := fun p => v (p.1,p.2.1,2)
    have e : hopping cut (trivialField N) 0 *ᵥ w=w := by
      funext ⟨x,s,a⟩
      have q := congrFun (k 0) (x,s,2)
      rw [translation] at q
      rw [hop_trivial]
      simpa [w] using q
    have z := no_constant cut 0 w e
    exact fun x s => congrFun z (x,s,2)
  constructor
  · intro k
    refine ⟨proj k,fun x y s a => ?_⟩
    by_cases e : a=2
    · subst a; rw [proj k,proj k]
    refine all_sites (fun z => v (z,s,a)) (fun z i => ?_) x y
    have q := congrFun (k i) (z,s,a)
    simpa [translation,e] using q
  · rintro ⟨zero,constant⟩ i
    funext ⟨x,s,a⟩
    rw [translation,constant _ x]
    by_cases e : a=2
    · subst a; rw [zero,mul_zero]
    simp [e]

/-- The vacuum is zero on a positive gauge fibre, even though insertion
of all generators has unit modulus. -/
theorem vacuum {r : ℕ} (g : Fin r ≃ Component N) :
    let A := onSpin chargeConj * overlap cut (links cut)
    berezinOn (gaussianOn A) = 0 ∧
      ‖berezinOn (gaussianOn A * Berezin.insertion g)‖ = 1 := by
  intro A
  let v : Component N → ℂ := fun p => if p.2.2 = 0 then 1 else 0
  have hv : v ≠ 0 := by
    intro h
    have t := congrFun h (0,0,0)
    simp [v] at t
  have z : overlap cut (links cut) *ᵥ v = 0 :=
    (kernel cut v).mpr ⟨by intro x s; simp [v,show (2:Fin 3)≠0 by decide],fun _ _ _ _ => rfl⟩
  have d : A.det=0 := exists_mulVec_eq_zero_iff.mp ⟨v,hv,by
    rw [show A = _ from rfl,← mulVec_mulVec,z,mulVec_zero]⟩
  have a := Berezin.square_norm A (charge_overlap cut _ (regular cut))
  rw [d] at a
  constructor
  · simpa using a
  rw [Berezin.saturated,Berezin.orientation_norm]

end
end Paper.FlatMode
