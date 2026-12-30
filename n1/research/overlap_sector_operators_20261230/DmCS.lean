import DmForm

/-!
# Hermitian symmetry and Cauchy–Schwarz from nonnegative squares
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

variable {F : localPoly T →ₗ[ℂ] ℂ} {c : ℝ}

theorem sym (s : Seed T) (h : Domination T F c) (A B : localPoly T) :
    conj (ker s F B A) = ker s F A B := by
  have p (U V : localPoly T) : (ker s F U V).im + (ker s F V U).im = 0 := by
    have j := (quad s h (U+V)).1
    rw [add_l] at j
    change (row s F U (U+V) + row s F V (U+V)).im = 0 at j
    rw [map_add,map_add] at j
    change (ker s F U U + ker s F U V + (ker s F V U + ker s F V V)).im = 0 at j
    simpa only [Complex.add_im,(quad s h U).1,(quad s h V).1,zero_add,add_zero] using j
  have q := p (Complex.I • A) B
  change (ker s F (Complex.I • A) B).im + (row s F B (Complex.I • A)).im = 0 at q
  rw [smul_l,map_smul,smul_eq_mul,Complex.conj_I,neg_mul,Complex.neg_im,
    Complex.I_mul_im,Complex.I_mul_im] at q
  apply Complex.ext
  · exact neg_add_eq_zero.mp q |>.symm
  · rw [Complex.conj_im]
    exact neg_eq_of_add_eq_zero_left (p A B)

theorem cs (s : Seed T) (h : Domination T F c) (hc : 0 ≤ c) (A B : localPoly T) :
    ‖ker s F A B‖ ≤ c * ‖vac T A‖ * ‖vac T B‖ := by
  letI : PreInnerProductSpace.Core ℂ (localPoly T) := {
    inner := ker s F
    conj_inner_symm := sym s h
    re_inner_nonneg := fun x => (quad s h x).2.1
    add_left := add_l s F
    smul_left := fun x y r => smul_l s F r x y }
  have a := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) A B
  change ‖ker s F A B‖ * ‖ker s F B A‖ ≤ (ker s F A A).re * (ker s F B B).re at a
  rw [← sym s h B A,Complex.norm_conj] at a
  apply (mul_self_le_mul_self_iff (norm_nonneg _) (by positivity)).mpr
  refine a.trans ?_
  convert mul_le_mul (quad s h A).2.2 (quad s h B).2.2 (quad s h B).2.1
    (by positivity) using 1
  ring

#print axioms DominatedState.sym
#print axioms DominatedState.cs
end DominatedState
