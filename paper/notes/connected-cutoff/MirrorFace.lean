import TraceMirror

/-! # Reflection of the doubled Wilson weight

Only an ordered space-time face changes base point under reflection.
Its matrix is conjugate to the inverse of the forward-oriented face.
The real trace, and hence the whole cutoff factor, is preserved.
-/
namespace Paper.Reflection
open Matrix
noncomputable section
variable {N : ℕ+}

def faceWeight (β : ℝ) (c : SU2 → ℝ) {N : ℕ+} (U : GaugeField (N*2))
    (p : Lattice (N*2) × Fin 4 × Fin 4) : ℝ :=
  if p.2.1 < p.2.2 then
    Real.exp (β/2 * (trace (plaquette U p.1 p.2.1 p.2.2).val).re) *
      c (plaquette U p.1 p.2.1 p.2.2)
  else 1

theorem faceWeight_nonneg (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (U : GaugeField (N*2)) (p : Lattice (N*2) × Fin 4 × Fin 4) :
    0 ≤ faceWeight β c U p := by
  unfold faceWeight
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (hc.nonneg _)
  · exact zero_le_one

theorem wilsonWeight_eq (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    wilsonWeight β c U = ∏ p, faceWeight β c U p := rfl

theorem plaquette_mirror_space (U : GaugeField (N*2)) (x : Lattice (N*2))
    {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) :
    plaquette (mirrorFineLinks U) x i j = plaquette U (fineMirror x) i j := by
  simp only [plaquette,mirrorFineLinks,if_neg hi,if_neg hj,
    fineMirror_step_space _ hi,fineMirror_step_space _ hj]

theorem plaquette_mirror_time (U : GaugeField (N*2)) (x : Lattice (N*2))
    {i : Fin 4} (hi : i ≠ 3) :
    let y := fineMirror (x + unitStep 3)
    plaquette (mirrorFineLinks U) x i 3 =
      (U (y,3))⁻¹ * (plaquette U y i 3)⁻¹ * U (y,3) := by
  have ht : fineMirror (x + unitStep 3) + unitStep 3 = fineMirror x := by
    rw [fineMirror_step_time,sub_add_cancel]
  dsimp only
  simp only [plaquette,mirrorFineLinks,if_neg hi,if_true,
    add_right_comm x (unitStep i) (unitStep 3),fineMirror_step_space _ hi,ht]
  group

private theorem trace_re_conj_inv (g a : SU2) :
    (trace (a⁻¹ * g⁻¹ * a).val).re = (trace g.val).re := by
  have ha : a.val * (a⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel a)
  change (trace ((a⁻¹).val * star g.val * a.val)).re = _
  rw [trace_mul_comm,← mul_assoc,ha,one_mul,Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re]

theorem faceWeight_mirror (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (U : GaugeField (N*2)) (x : Lattice (N*2)) (i j : Fin 4) :
    faceWeight β c (mirrorFineLinks U) (x,i,j) =
      faceWeight β c U ((if j = 3 then fineMirror (x + unitStep 3) else fineMirror x),i,j) := by
  by_cases hij : i < j
  · have hi : i ≠ 3 := by omega
    simp only [faceWeight,if_pos hij]
    by_cases hj : j = 3
    · subst j
      obtain ⟨f,_,hf⟩ := hc.smooth
      simp only [if_true,plaquette_mirror_time U x hi,hf,trace_re_conj_inv]
    · rw [if_neg hj,plaquette_mirror_space U x hi hj]
  · simp only [faceWeight,if_neg hij]

theorem wilsonWeight_mirror (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (U : GaugeField (N*2)) :
    wilsonWeight β c (mirrorFineLinks U) = wilsonWeight β c U := by
  let f := fun p : Lattice (N*2) × Fin 4 × Fin 4 =>
    ((if p.2.2 = 3 then fineMirror (p.1 + unitStep 3) else fineMirror p.1),p.2)
  have hf : Function.Involutive f := by
    rintro ⟨x,i,j⟩
    by_cases hj : j = 3
    · simp only [f,if_pos hj]
      rw [fineMirror_step_time x,sub_add_cancel,fineMirror_twice]
    · simp only [f,if_neg hj,fineMirror_twice]
  rw [wilsonWeight_eq,wilsonWeight_eq]
  refine Fintype.prod_equiv (Equiv.ofBijective f hf.bijective) _ _ ?_
  rintro ⟨x,i,j⟩
  exact faceWeight_mirror β hc U x i j

end
end Paper.Reflection
