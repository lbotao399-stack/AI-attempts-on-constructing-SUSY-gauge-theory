import TargetReconstruction.Rotation.Rate

/-! # Polynomial form on circles through the last coordinate -/

namespace TargetReconstruction.Rotation.Harmonic
open Paper Matrix Complex Polynomial
noncomputable section

abbrev Base := Fin 3 → ℝ

def point (x : Base) (y : ℝ) : Space :=
  WithLp.toLp 2 (Fin.snoc x y : Fin 4 → ℝ)

@[simp] lemma point_first (x : Base) (y : ℝ) (i : Fin 3) :
    point x y i.castSucc = x i := @Fin.snoc_castSucc 3 (fun _ => ℝ) y x i

@[simp] lemma point_last (x : Base) (y : ℝ) :
    point x y (3 : Fin 4) = y := @Fin.snoc_last 3 (fun _ => ℝ) y x

lemma point_norm (x : Base) (y : ℝ) :
    ‖point x y‖ ^ 2 = (∑ i, x i ^ 2) + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Real.norm_eq_abs]

/-- Each section is affine in the last coordinate with polynomial coefficients. -/
def Sections (N : ℕ) (g : Base → ℝ → ℂ) : Prop :=
  ∀ x y, (∑ i, x i ^ 2) + y ^ 2 = 1 → ∀ i, 0 < x i ^ 2 + y ^ 2 →
    ∃ p q : ℂ[X], p.natDegree ≤ N ∧ q.natDegree ≤ N ∧
      ∀ t z : ℝ, t ^ 2 + z ^ 2 = x i ^ 2 + y ^ 2 →
        g (Function.update x i t) z = p.eval (t : ℂ) + z * q.eval (t : ℂ)

private lemma on_circle {N : ℕ} {g : ℝ → ℂ} (hg : Trigonometric N g)
    {r : ℝ} (hr : 0 < r) :
    ∃ p q : ℂ[X], p.natDegree ≤ N ∧ q.natDegree ≤ N ∧
      ∀ θ : ℝ, g θ = p.eval (↑(r * Real.cos θ)) +
        (↑(r * Real.sin θ) : ℂ) * q.eval (↑(r * Real.cos θ)) := by
  obtain ⟨c, hc⟩ := hg
  let s := Finset.Icc (-(N : ℤ)) N
  let u : ℂ[X] := C (r : ℂ)⁻¹ * X
  have deg (p : ℂ[X]) (hp : p.natDegree ≤ N) : (p.comp u).natDegree ≤ N := by
    have hu : u.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans_eq natDegree_X
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hp hu).trans_eq (mul_one N))
  refine ⟨∑ n ∈ s, C (c n) * (Chebyshev.T ℂ n).comp u,
    ∑ n ∈ s, C (c n * I * (r : ℂ)⁻¹) * (Chebyshev.U ℂ (n-1)).comp u, ?_, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
    apply (natDegree_C_mul_le _ _).trans
    apply deg
    rw [Chebyshev.natDegree_T]
    omega
  · apply natDegree_sum_le_of_forall_le
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
    apply (natDegree_C_mul_le _ _).trans
    apply deg
    rw [Chebyshev.natDegree_U]
    omega
  · intro θ
    have hne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have he : u.eval ↑(r * Real.cos θ) = cos θ := by
      simp [u, hne]
    rw [hc, eval_finsetSum, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have hs := Chebyshev.U_complex_cos (θ : ℂ) (n-1)
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at hs
    simp only [eval_mul, eval_C, eval_comp, he, Chebyshev.T_complex_cos]
    rw [show I * (n : ℂ) * θ = (n * (θ : ℂ)) * I by ring, ← cos_add_sin_I, ← hs,
      ofReal_mul, ofReal_sin]
    field_simp

private lemma rotate (x : Base) (i : Fin 3) (r θ : ℝ) :
    moved (planar i.castSucc (3 : Fin 4) θ) (point (Function.update x i r) 0) =
      point (Function.update x i (r * Real.cos θ)) (r * Real.sin θ) := by
  have h : i.castSucc ≠ 3 := i.castSucc_ne_last
  have row (j) : planar i.castSucc (3 : Fin 4) θ i.castSucc j =
      (if j = i.castSucc then Real.cos θ else 0) +
      (if j = 3 then -Real.sin θ else 0) := by
    by_cases hj : j = i.castSucc <;> simp [planar,hj,h]
  have last (j) : planar i.castSucc (3 : Fin 4) θ (3 : Fin 4) j =
      (if j = 3 then Real.cos θ else 0) +
      (if j = i.castSucc then Real.sin θ else 0) := by
    by_cases hj : j = 3 <;> simp [planar,hj,h.symm]
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [moved, mulVec, dotProduct, last, add_mul, Finset.sum_add_distrib, ite_mul, mul_comm]
  · by_cases hk : k = i
    · subst k
      simp [moved, mulVec, dotProduct, row, add_mul, Finset.sum_add_distrib, ite_mul, mul_comm]
    · simp [moved, mulVec, dotProduct, planar, hk, show k.castSucc ≠ 3 from k.castSucc_ne_last, ite_mul]

lemma update_sq (x : Base) (i : Fin 3) (t : ℝ) :
    (∑ j, (Function.update x i t j) ^ 2) = (∑ j, x j ^ 2) - x i ^ 2 + t ^ 2 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => x j ^ 2) (Finset.mem_univ i)]
  simp only [Function.update_self, add_sub_cancel_right]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by simp [ (Finset.mem_erase.mp hj).1 ]

lemma sections_of_trig {N : ℕ} {f : Space → ℂ}
    (hf : ∀ i j, i ≠ j → ∀ x : Space, ‖x‖ = 1 →
      Trigonometric N fun θ => f (moved (planar i j θ) x)) :
    Sections N (fun x y => f (point x y)) := by
  intro x y hxy i hi
  let r := Real.sqrt (x i ^ 2 + y ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hi
  have hsq : r ^ 2 = x i ^ 2 + y ^ 2 := Real.sq_sqrt hi.le
  have hnorm : ‖point (Function.update x i r) 0‖ = 1 := by
    have h := point_norm (Function.update x i r) 0
    rw [update_sq] at h
    nlinarith [norm_nonneg (point (Function.update x i r) 0)]
  obtain ⟨p,q,hp,hq,h⟩ := on_circle (hf i.castSucc 3 i.castSucc_ne_last _ hnorm) hr
  refine ⟨p,q,hp,hq,?_⟩
  intro t z htz
  let w : ℂ := ⟨t,z⟩
  have hw : ‖w‖ = r := by
    rw [norm_def, normSq_apply]
    change Real.sqrt (t * t + z * z) = _
    rw [← sq, ← sq, htz]
  have ht : r * Real.cos w.arg = t := by rw [← hw]; exact norm_mul_cos_arg w
  have hz : r * Real.sin w.arg = z := by rw [← hw]; exact norm_mul_sin_arg w
  simpa only [rotate, ht, hz] using h w.arg

end
end TargetReconstruction.Rotation.Harmonic
