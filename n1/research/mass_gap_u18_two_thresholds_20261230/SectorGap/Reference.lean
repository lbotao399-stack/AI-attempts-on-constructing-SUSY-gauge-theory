import SectorGap.FinitePrice

/-!
# The normalized six-channel reference

The masses are first, then the temporal axial component, then the
three spatial components. check_price.py computes the coefficients
of the mixed polynomial by a separate Pfaffian calculation. The limit
below is an input about the lattice. The determinant, block condition,
clustering of the reference and diagonal choice are proved here.
-/

noncomputable section
open scoped Topology
open Filter GoT LatticeGap LatticeDag

namespace SectorGap.Point.Reference

def swap : Six := (Equiv.swap (0 : Fin 6) 1).permMatrix ℂ
def matrix : Six := Matrix.diagonal ![3,3,6,-6,-6,-6] * swap

theorem determinant : matrix.det = 11664 := by
  have h : swap.det = -1 := by
    unfold swap
    rw [Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]
    simp
  rw [matrix, Matrix.det_mul, h, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

theorem block (b : ℂ) : twoFour b * matrix = matrix * twoFour b := by
  have e (i j : Fin 6) : swap i j = if Equiv.swap (0 : Fin 6) 1 i = j then 1 else 0 := by
    simp [swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  ext i j
  simp only [matrix,twoFour,Matrix.mul_diagonal,Matrix.diagonal_mul,e]
  split
  · subst j
    fin_cases i <;> norm_num [Equiv.swap_apply_def] <;> ring
  · simp

def inv (t : ℕ) (x : ℝ) : ℝ := (2 * ((t : ℝ) + 1) + x)⁻¹

/-- Free reflected residual of one distance d in units of the
channel scale. Distances 2,1,1,1 enter the sum. -/
def polynomial (d : ℝ) (t : ℕ) : ℝ :=
  let a := d⁻¹ ^ 6
  let b := inv t d ^ 6
  let c := inv t 0 ^ 3 * inv t (2*d) ^ 3
  162*b^2 - 300*b*c + 900*c^2 + 300*a*c - 96*a*b

def total (t : ℕ) : ℝ := polynomial 2 t + 3 * polynomial 1 t

theorem inv_zero (x : ℝ) : Tendsto (fun t => inv t x) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℕ => (t : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ (h.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))

theorem cluster (d : ℝ) : Tendsto (polynomial d) atTop (𝓝 0) := by
  have b := (inv_zero d).pow 6
  have c := ((inv_zero 0).pow 3).mul ((inv_zero (2*d)).pow 3)
  have l := (((((b.pow 2).const_mul 162).sub ((b.const_mul 300).mul c)).add
    ((c.pow 2).const_mul 900)).add (c.const_mul (300 * d⁻¹ ^ 6))).sub (b.const_mul (96 * d⁻¹ ^ 6))
  unfold polynomial
  simpa using l

theorem zero : Tendsto total atTop (𝓝 0) := by
  simpa [total] using (cluster 2).add ((cluster 1).const_mul 3)

variable {tr : Trajectory}

/-- A sufficient scalar scaling test. No limits of separate entries
or operator or sector hypotheses occur in it. -/
def Scaling (R : Renormalization tr) : Prop :=
  ∃ (V : Fin 6 → Label) (r s : ℕ → ℝ), (∀ a, V a ∈ Label.dim 6) ∧
    (∀ ε > 0, ∀ᶠ q in atTop, fit (r q) (s q) ε) ∧
    ∀ t, Tendsto (fun p : ℕ × Stage =>
      price (sample R p.2) NameList.ρ V matrix (r p.1) (s p.1) t)
      (atTop.curry layers) (𝓝 (total t))

theorem stable {R : Renormalization tr} (a : Scaling R) : Stable R := by
  obtain ⟨V,r,s,dim,fit,lim⟩ := a
  refine ⟨V,matrix,⟨dim,by rw [determinant]; norm_num,block⟩,?_⟩
  intro ε he
  obtain ⟨t,ht⟩ := (zero.eventually_lt_const he).exists
  have small := (lim t).eventually_lt_const ht
  rw [eventually_curry_iff] at small
  obtain ⟨q,b,h⟩ := ((fit ε he).and small).exists
  exact ⟨r q,s q,t,b,h.mono fun _ e => e.le⟩

theorem regulator {R : Renormalization tr} (a : Scaling R) : Regulator R :=
  (stable a).test

end SectorGap.Point.Reference

#print axioms SectorGap.Point.Reference.determinant
#print axioms SectorGap.Point.Reference.block
#print axioms SectorGap.Point.Reference.cluster
#print axioms SectorGap.Point.Reference.zero
#print axioms SectorGap.Point.Reference.stable
#print axioms SectorGap.Point.Reference.regulator
