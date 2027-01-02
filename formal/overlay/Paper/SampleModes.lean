import Paper.FlatKernel

/-! # Sampling the eight flat zero modes

Take one value of every constant transverse spin and color component.
The subtraction of the corresponding coordinate projector makes the
Dirac matrix invertible. The sample site may depend on the spin. -/

namespace Paper.FlatMode
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

lemma adjoint_kernel (V : GaugeField N) (h : Regular V) (v : Component N → ℂ)
    (z : overlap cut V *ᵥ v = 0) : star (overlap cut V) *ᵥ v = 0 := by
  letI : CStarAlgebra (FieldOp N) := YM.CF.opCStarAlgebra
  have s := YM.CF.Lat.band adjointHom V cut (plaq_regular V h)
  have e := overlap_real (YM.CF.Lat.frame adjointHom V cut) s
  rw [overlap_is cut V h] at e
  have t := congrArg (fun M : FieldOp N => M *ᵥ v) e
  simpa only [add_mulVec,z,zero_add,smul_mulVec,← mulVec_mulVec,mulVec_zero,smul_zero] using t

variable (f : Fin 4 → Lattice N)

def sample : FieldOp N :=
  diagonal fun p => if p.2.2 ≠ 2 ∧ p.1 = f p.2.1 then 1 else 0

lemma zero_sample (v : Component N → ℂ)
    (h : overlap cut (links cut) *ᵥ v = sample f *ᵥ v)
    (s : Fin 4) (a : Fin 3) (ne : a ≠ 2) : v (f s,s,a)=0 := by
  let u : Component N → ℂ := fun p => if p.2=(s,a) then 1 else 0
  have k : overlap cut (links cut) *ᵥ u = 0 :=
    (kernel cut u).mpr ⟨by intro x i; simp [u,Ne.symm ne],fun _ _ _ _ => rfl⟩
  have z : star u ᵥ* overlap cut (links cut) = 0 := by
    have t := congrArg star (adjoint_kernel cut _ (regular cut) u k)
    rwa [star_mulVec,star_eq_conjTranspose,conjTranspose_conjTranspose,star_zero] at t
  have q : star u ⬝ᵥ sample f *ᵥ v = 0 := by
    rw [← h,dotProduct_mulVec,z,zero_dotProduct]
  rw [dotProduct,Finset.sum_eq_single (f s,s,a)] at q
  · simpa [u,sample,mulVec_diagonal,ne] using q
  · rintro ⟨x,t,b⟩ _ n
    by_cases e : (t,b)=(s,a)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have d : x ≠ f t := fun l => n (by rw [l])
      simp [sample,mulVec_diagonal,d]
    simp [u,e]
  simp

theorem sample_det : (overlap cut (links cut) - sample f).det ≠ 0 := by
  intro e
  obtain ⟨v,n,h⟩ := exists_mulVec_eq_zero_iff.mpr e
  rw [sub_mulVec,sub_eq_zero] at h
  have z := zero_sample cut f v h
  have r : sample f *ᵥ v=0 := by
    funext ⟨x,s,a⟩
    rw [sample,mulVec_diagonal]
    split
    · rename_i d
      change a ≠ 2 ∧ x = f s at d
      rw [d.2,z s a d.1,mul_zero,Pi.zero_apply]
    exact zero_mul _
  have q := (kernel cut v).mp (h.trans r)
  apply n
  funext ⟨x,s,a⟩
  by_cases b : a=2
  · subst a; exact q.1 x s
  exact (q.2 x (f s) s a).trans (z s a b)

end
end Paper.FlatMode
