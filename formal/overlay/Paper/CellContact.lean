import Paper.GluinoGap

/-! # Squared norm and disjointness of the actual Step 7 rows

Evaluate the second row at a site of the first cell, and then use
unitarity there. Neither a flat field nor an uncut transport is needed. -/

namespace Paper.Split
open Matrix
noncomputable section
variable {N : ℕ+} {b : ℕ} (cut : Lattice N) (U : GaugeField N)

private lemma row (hN : b ∣ N.val) (y z : Lattice N) (hy : ∀ i, offset b y i=0)
    (d : Fin 4 → Fin b) (s t : Fin 4) (j k : Fin 3) :
    gluinoAverage b cut U (z,t,j) (y+cellPoint d,s,k) =
    if z=y ∧ t=s then ((b:ℂ)^4)⁻¹*(frame b (gluinoLink cut U) (y+cellPoint d)).val j k else 0 := by
  classical
  simp only [gluinoAverage,of_apply]
  by_cases h : (∀ i, offset b z i=0) ∧ t=s
  · rw [if_pos h]
    have e (l : Fin 4 → Fin b) : z+cellPoint l=y+cellPoint d ↔ (z=y ∧ l=d) := by
      constructor
      · intro p
        have g := congrArg (fun x => corner b x 0) p
        simp only [point_corner hN z h.1,point_corner hN y hy] at g
        refine ⟨g,funext fun i => Fin.ext ?_⟩
        simpa only [point_offset hN z h.1,point_offset hN y hy] using
          congrArg (fun x => offset b x i) p
      · rintro ⟨rfl,rfl⟩
        rfl
    simp only [e]
    by_cases u : z=y
    · simp [u,h.2]
    · simp [u]
  · have k : ¬(z=y ∧ t=s) := by rintro ⟨rfl,rfl⟩; exact h ⟨hy,rfl⟩
    rw [if_neg h,if_neg k]

private lemma apply_row (y : Lattice N) (hy : ∀ i, offset b y i=0)
    (s : Fin 4) (i : Fin 3) (v : Component N → ℂ) :
    (gluinoAverage b cut U *ᵥ v) (y,s,i) =
      ((b:ℂ)^4)⁻¹ * ∑ d : Fin 4 → Fin b, ∑ k,
        (frame b (gluinoLink cut U) (y+cellPoint d)).val i k*v (y+cellPoint d,s,k) := by
  have e := congrArg (fun w : EuclideanSpace ℂ (Fin 3) => w i) (average_apply cut U v b s y)
  simp only [cellMean,if_pos hy,frame_map] at e
  simpa [rotation_apply,mulVec,dotProduct,spinPart] using e

/-- The square is b⁻⁴ on corner rows, zero elsewhere. -/
theorem rows (hb : 0<b) (hN : b ∣ N.val) (p q : Component N) :
    (gluinoAverage b cut U * star (gluinoAverage b cut U)) p q =
    if (∀ i, offset b p.1 i=0) ∧ p=q then ((b:ℂ)^4)⁻¹ else 0 := by
  classical
  obtain ⟨y,s,i⟩ := p
  obtain ⟨z,t,j⟩ := q
  by_cases hy : ∀ i, offset b y i=0
  · let v := fun p => star (gluinoAverage b cut U (z,t,j) p)
    change (gluinoAverage b cut U *ᵥ v) (y,s,i) = _
    rw [apply_row cut U y hy]
    by_cases h : z=y ∧ t=s
    · obtain ⟨rfl,rfl⟩ := h
      have u (d : Fin 4 → Fin b) :
          (∑ k, (frame b (gluinoLink cut U) (z+cellPoint d)).val i k*v (z+cellPoint d,t,k)) =
          ((b:ℂ)^4)⁻¹*(1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
        let M := frame b (gluinoLink cut U) (z+cellPoint d)
        have g : M.val*star M.val=1 := mem_unitaryGroup_iff.mp M.property
        rw [← g,mul_apply,Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [v,row cut U hN z z hy d,M,mul_left_comm]
      simp only [u,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
      have nz : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
      simp [hy,Matrix.one_apply,nz]
    · have d : (y,s,i) ≠ (z,t,j) := fun e => h ⟨(congrArg Prod.fst e).symm,(congrArg (fun a => a.2.1) e).symm⟩
      simp [v,row cut U hN y z hy,h,d]
  · simp [mul_apply,gluinoAverage,hy]

end
end Paper.Split
