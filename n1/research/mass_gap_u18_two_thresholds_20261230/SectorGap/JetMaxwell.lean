import SectorGap.JetPlane

/-!
# Polynomial Maxwell solutions at every order in radial gauge

The antisymmetric form is integrated once, with the factor 1/(r+2).
The equations below use real Fréchet derivatives everywhere.
-/

noncomputable section
open scoped ContDiff
namespace SectorGap.Jet

def arm (p h : Four) (i : Fin 4) : Four := fun j => form p h j i

def potential (p h : Four) (n : ℕ) (i : Fin 4) : Scalar :=
  fun x => ((n:ℂ)+2)⁻¹ * (phase (arm p h i) x * plane p n x)

theorem arm_apply (p h : Four) (i : Fin 4) (x : Point) :
    phase (arm p h i) x = phase p x * h i - phase h x * p i := by
  simp only [phase_apply,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold arm form
  ring

theorem potential_smooth (p h : Four) (n : ℕ) (i : Fin 4) :
    ContDiff ℝ ∞ (potential p h n i) :=
  contDiff_const.mul ((phase (arm p h i)).contDiff.mul (plane_smooth p n))

theorem radial (p h : Four) (n : ℕ) (x : Point) :
    ∑ i, (x i : ℂ) * potential p h n i x = 0 := by
  calc
    _ = ((n:ℂ)+2)⁻¹ * ((phase p x * phase h x - phase h x * phase p x) * plane p n x) := by
      conv_rhs =>
        arg 2
        arg 1
        lhs
        arg 2
        rw [phase_apply]
      conv_rhs =>
        arg 2
        arg 1
        rhs
        arg 2
        rw [phase_apply]
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [potential,arm_apply]
      ring
    _ = _ := by ring

theorem d_potential (p h : Four) (n : ℕ) (i j : Fin 4) (x : Point) :
    d i (potential p h n j) x = ((n:ℂ)+2)⁻¹ *
      (phase (arm p h j) x * (p i * prev p n x) + plane p n x * form p h i j) := by
  unfold potential
  rw [d_const_mul _ ((phase (arm p h j)).differentiable.mul (plane_diff p n)),
    d_mul i (phase (arm p h j)).differentiable (plane_diff p n),d_plane]
  have ax : d i (phase (arm p h j)) x = form p h i j := by
    rw [d,(phase _).fderiv,phase_axis]
    rfl
  rw [ax]

theorem curl (p h : Four) (n : ℕ) (i j : Fin 4) (x : Point) :
    d i (potential p h n j) x - d j (potential p h n i) x = form p h i j * plane p n x := by
  have hn : (n:ℂ)+2 ≠ 0 := by
    simpa [Nat.cast_succ,add_assoc,one_add_one_eq_two] using succ_ne (n+1)
  rw [d_potential,d_potential,← mul_sub,inv_mul_eq_iff_eq_mul₀ hn,arm_apply,arm_apply]
  calc
    _ = form p h i j * (phase p x * prev p n x + 2 * plane p n x) := by unfold form; ring
    _ = _ := by rw [phase_prev]; ring

theorem divergence {p h : Four} (a : dot p p = 0) (b : dot p h = 0)
    (n : ℕ) (j : Fin 4) (x : Point) :
    ∑ i, d i (fun y => d i (potential p h n j) y - d j (potential p h n i) y) x = 0 := by
  calc
    _ = (∑ i, p i * form p h i j) * prev p n x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [curl,d_const_mul _ (plane_diff p n),d_plane]
      ring
    _ = _ := by rw [maxwell a b,zero_mul]

theorem read_curl (u v : Spinor) (h : Four) (n : ℕ) (i j : Fin 4)
    (t : List (Fin 2 × Fin 2)) :
    let p := momentum u v
    read t (fun x => d i (potential p h n j) x - d j (potential p h n i) x) =
      if t.length = n then form p h i j * (t.map (fun k => u k.1 * v k.2)).prod else 0 := by
  simp only [curl,read_plane]

end SectorGap.Jet

#print axioms SectorGap.Jet.arm_apply
#print axioms SectorGap.Jet.potential_smooth
#print axioms SectorGap.Jet.radial
#print axioms SectorGap.Jet.d_potential
#print axioms SectorGap.Jet.curl
#print axioms SectorGap.Jet.divergence
#print axioms SectorGap.Jet.read_curl
