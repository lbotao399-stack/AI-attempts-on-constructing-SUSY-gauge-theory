import TargetReconstruction.Twisted.Defs

/-! Following Paper/Wilson.lean, the twisted weight is nonnegative and its
nonzero values force regularity of the coarse links. Central signs disappear
in the adjoint representation. -/

namespace TargetReconstruction
open Matrix Paper
open scoped Matrix.Norms.L2Operator

variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

lemma twistedWeight_nonneg (h : IsCutoff c) (U : GaugeField N) :
    0 ≤ twistedWeight β c U := by
  refine Finset.prod_nonneg fun p _ => ?_
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (h.nonneg _)
  · exact zero_le_one

private lemma adjoint_flux (x : Lattice N) (i j : Fin 4) (g : SU2) :
    adjointHom (fluxSign x i j * g) = adjointHom g := by
  have m : adjointHom minusOne = adjointHom 1 := by
    apply Subtype.ext
    change adjoint minusOne = adjoint 1
    simp [adjoint, minusOne]
  unfold fluxSign
  split
  · rw [map_mul, m, map_one, one_mul]
  · rw [one_mul]

/-- A representative close to one, up to the kernel of the adjoint action. -/
private def SmallRep (g : SU2) (r : ℝ) : Prop :=
  ∃ a : SU2, adjointHom a = adjointHom g ∧ size a ≤ r

private lemma SmallRep.mul {g k : SU2} {r s : ℝ} (a : SmallRep g r) (b : SmallRep k s) :
    SmallRep (g * k) (r + s) := by
  obtain ⟨x,hx,px⟩ := a
  obtain ⟨y,hy,py⟩ := b
  exact ⟨x*y, by rw [map_mul, hx, hy, map_mul], (size_mul x y).trans (add_le_add px py)⟩

private lemma SmallRep.conjugate {g : SU2} {r : ℝ} (a : SmallRep g r) (k : SU2) :
    SmallRep (k*g*k⁻¹) r := by
  obtain ⟨x,hx,px⟩ := a
  exact ⟨k*x*k⁻¹, by simp only [map_mul, hx], by rwa [size_conj]⟩

private lemma twisted_small (h : IsCutoff c) {U : GaugeField N} (n : twistedWeight β c U ≠ 0)
    (x : Lattice N) (i j : Fin 4) (ij : i ≠ j) : SmallRep (plaquette U x i j) (1/1000) := by
  have k : ∀ a b : Fin 4, a < b → SmallRep (plaquette U x a b) (1/1000) := by
    intro a b ab
    have p := (Finset.prod_ne_zero_iff.mp n) (x,a,b) (Finset.mem_univ _)
    rw [if_pos ab] at p
    exact ⟨_, adjoint_flux x a b _, h.small _ (right_ne_zero_of_mul p)⟩
  rcases lt_or_gt_of_ne ij with lt | gt
  · exact k i j lt
  · obtain ⟨y,hy,py⟩ := k j i gt
    rw [plaquette_flip]
    exact ⟨y⁻¹, by rw [map_inv, hy, map_inv], by rwa [size_inv]⟩

lemma twisted_regular (h : IsCutoff c) {U : GaugeField (N*2)} (n : twistedWeight β c U ≠ 0) :
    Paper.Regular (fermionLinks U) := by
  intro x i j ij
  obtain ⟨a,b,c',d,q⟩ := loop_split U x i j
  have f := fun y k => (twisted_small h n y i j ij).conjugate k
  have t := (((f (fineSite x + unitStep i) a).mul
    (f (fineSite x + unitStep i + unitStep j) b)).mul
    (f (fineSite x) c')).mul (f (fineSite x + unitStep j) d)
  rw [← q] at t
  obtain ⟨g,hg,pg⟩ := t
  have e : adjoint g = adjoint (plaquette (fermionLinks U) x i j) := congrArg Subtype.val hg
  rw [← e]
  have bound := adjoint_near g
  change _ ≤ 2 * size g at bound
  linarith

end TargetReconstruction
