import SectorGap.VacGrowth

/-!
# Scalar residual moments for a graph denominator

One real polynomial in the single symmetric operator D suffices
at each precision. The second vacuum moment goes to zero while the
fourth need only stay bounded. Neither the coefficients nor the
degrees of the polynomials need uniform bounds.
-/

noncomputable section
namespace SectorGap.Inverse
open Defect
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D W : Module.End ℂ E} {x : E}

/-- R(D) = 1 - D P(D) with real P. -/
def error (D : Module.End ℂ E) (m : ℕ) (c : ℕ → ℝ) : Module.End ℂ E :=
  1 - ∑ k ∈ Finset.range m, (c k : ℂ) • D ^ (k+1)

def Fourth (D : Module.End ℂ E) (x : E) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ (m : ℕ) (c : ℕ → ℝ),
    (⟪x,((error D m c) ^ 2) x⟫_ℂ).re ≤ ε ^ 2 ∧
    (⟪x,((error D m c) ^ 4) x⟫_ℂ).re ≤ C ^ 2

theorem commutes (h : Commute D W) (m : ℕ) (c : ℕ → ℝ) :
    Commute (error D m c) W := by
  have e := Commute.sum_left (Finset.range m) (fun k => (c k : ℂ) • D ^ (k+1)) W
    (fun k _ => (h.pow_left (k+1)).smul_left _)
  show (1 - _) * W = W * (1 - _)
  rw [sub_mul,mul_sub,one_mul,mul_one,e.eq]

theorem symmetric (h : Denominator D) (m : ℕ) (c : ℕ → ℝ) (y z : E) :
    ⟪error D m c y,z⟫_ℂ = ⟪y,error D m c z⟫_ℂ := by
  simp only [error, LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, move_powers h.symm]

theorem square {R : Module.End ℂ E} (s : ∀ y z, ⟪R y,z⟫_ℂ = ⟪y,R z⟫_ℂ) (n : ℕ) (v : E) :
    (⟪v,(R ^ (n+n)) v⟫_ℂ).re = ‖(R ^ n) v‖ ^ 2 := by
  rw [pow_add,Module.End.mul_apply,← move_powers s,self_re]

theorem Fourth.bounds (h : Denominator D) (p : Fourth D x) :
    ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ (m : ℕ) (c : ℕ → ℝ),
      ‖error D m c x‖ ≤ ε ∧ ‖((error D m c) ^ 2) x‖ ≤ C := by
  obtain ⟨C,hC,b⟩ := p
  refine ⟨C,hC,fun ε he => ?_⟩
  obtain ⟨m,c,u,v⟩ := b ε he
  have s := symmetric h m c
  have two := square s 1 x
  rw [pow_one] at two
  exact ⟨m,c,le_of_sq_le_sq (two.symm.trans_le u) he.le,
    le_of_sq_le_sq ((square s 2 x).symm.trans_le v) hC⟩

/-- Killing every positive power leaves the residual unchanged
under the functional. -/
theorem unchanged (f : E →L[ℂ] ℂ) (zero : ∀ k : ℕ, f ((D ^ (k+1)) x) = 0)
    (m : ℕ) (c : ℕ → ℝ) : f (error D m c x) = f x := by
  simp only [error, LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sub, map_sum, map_smul, zero, smul_zero, Finset.sum_const_zero,
    sub_zero]

/-- An algebraic spectator, possibly unbounded, and its formal
adjoint on the same domain. -/
def Carries (D : Module.End ℂ E) (x v : E) : Prop :=
  ∃ W Z : Module.End ℂ E, Commute D W ∧ (∀ y u, ⟪y,W u⟫_ℂ = ⟪Z y,u⟫_ℂ) ∧ v = W x

theorem start (D : Module.End ℂ E) (x : E) : Carries D x x :=
  ⟨1,1,Commute.one_right _,by simp,by simp⟩

theorem Carries.add_letter {v : E} (t : Carries D x v) {B Z : Module.End ℂ E}
    (b : Commute D B) (adj : ∀ y u, ⟪y,B u⟫_ℂ = ⟪Z y,u⟫_ℂ) : Carries D x (B v) := by
  obtain ⟨W,U,w,a,rfl⟩ := t
  exact ⟨B * W,U * Z,b.mul_right w,fun y u => (adj y (W u)).trans (a (Z y) u),rfl⟩

theorem Carries.power {v : E} (t : Carries D x v) {B : Module.End ℂ E}
    (b : Denominator B) (ab : Commute D B) (n : ℕ) : Carries D x ((B^n) v) :=
  t.add_letter (ab.pow_right n) (Z := B^n) (fun y u => (move_powers b.symm n y u).symm)

/-- The fourth moment gives a uniform bound after applying the
spectator, even if its norm cannot be bounded on the whole space. -/
theorem spectator {Z : Module.End ℂ E} (h : Denominator D) (w : Commute D W)
    (adj : ∀ y v, ⟪y,W v⟫_ℂ = ⟪Z y,v⟫_ℂ) (m : ℕ) (c : ℕ → ℝ) :
    ‖error D m c (W x)‖ ^ 2 ≤ ‖Z (W x)‖ * ‖((error D m c) ^ 2) x‖ := by
  rw [← self_re, symmetric h m c, ← Module.End.mul_apply, ← pow_two, ← Module.End.mul_apply,
    ((commutes w m c).pow_left 2).eq, Module.End.mul_apply, adj]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

end SectorGap.Inverse

#print axioms SectorGap.Inverse.commutes
#print axioms SectorGap.Inverse.symmetric
#print axioms SectorGap.Inverse.square
#print axioms SectorGap.Inverse.Fourth.bounds
#print axioms SectorGap.Inverse.unchanged
#print axioms SectorGap.Inverse.start
#print axioms SectorGap.Inverse.Carries.add_letter
#print axioms SectorGap.Inverse.Carries.power
#print axioms SectorGap.Inverse.spectator
