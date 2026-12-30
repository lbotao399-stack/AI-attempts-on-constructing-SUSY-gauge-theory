import LatticeMove.Smear
import LatticeMove.ReflectPoly

/-!
# The reflected smeared fields
-/

open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag LatticeDag.Symmetry GoT
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LatticeMove

/-- The reflection of one coordinate of Euclidean space, as a linear map. -/
def flipL (μ : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun ν => if ν = μ then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ

theorem flipL_apply (μ ν : Fin 4) (x : E4) : flipL μ x ν = if ν = μ then -x ν else x ν := by
  simp only [flipL, LinearIsometryEquiv.piLpCongrRight_apply]
  split
  · next h => subst h; simp
  · next h => simp [h]

theorem flipL_single (μ ν : Fin 4) :
    flipL μ (EuclideanSpace.single ν (1 : ℝ)) = (if ν = μ then (-1 : ℝ) else 1) • EuclideanSpace.single ν (1 : ℝ) := by
  ext κ
  rw [flipL_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]
  by_cases h : κ = ν
  · subst h; split <;> simp
  · simp [h]

/-- A derivative of a reflected test function. -/
theorem profile_flip {f g : Test} {μ : Fin 4} (h : ∀ x, g x = star (f (flipL (μ + 1) x))) (γ : List (Fin 4)) (x : E4) :
    profile γ g x = sign μ γ * star (profile γ f (flipL (μ + 1) x)) := by
  induction γ generalizing x with
  | nil => simpa [sign] using h x
  | cons ν γ ih =>
    change SchwartzMap.pderivCLM ℂ _ (profile γ g) x = _ * star (SchwartzMap.pderivCLM ℂ _ (profile γ f) (flipL (μ + 1) x))
    rw [SchwartzMap.pderivCLM_apply, SchwartzMap.pderivCLM_apply]
    have e : (profile γ g : E4 → ℂ) = fun y => sign μ γ * star (profile γ f (flipL (μ + 1) y)) := funext ih
    have d : HasFDerivAt (𝕜 := ℝ) (profile γ f : E4 → ℂ) (fderiv ℝ (profile γ f : E4 → ℂ) (flipL (μ + 1) x)) (flipL (μ + 1) x) :=
      (SchwartzMap.differentiableAt (profile γ f)).hasFDerivAt
    have d1 := d.comp x (flipL (μ + 1)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have d2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x d1).const_mul (sign μ γ)
    have d3 := d2.fderiv
    change fderiv ℝ (fun y => sign μ γ * star (profile γ f (flipL (μ + 1) y))) x = _ at d3
    rw [e, d3]
    change sign μ γ * star (fderiv ℝ (profile γ f : E4 → ℂ) (flipL (μ + 1) x) (flipL (μ + 1) (EuclideanSpace.single (ν + 1) 1))) = _
    rw [flipL_single, map_smul, sign_cons, star_smul]
    have c : (ν + 1 = μ + 1) = (ν = μ) := propext (add_left_inj 1)
    simp only [c]
    by_cases hν : ν = μ
    · simp [hν, sign]
    · simp [hν, sign]

variable {tr : Trajectory}

theorem coord_flip {n : ℕ} [NeZero n] {c : Fin n} (h : c.val ≠ 0) : ((-c).val : ℝ) = n - c.val := by
  have hc := c.isLt
  have : (-c).val = n - c.val := by
    rw [Fin.coe_neg, Nat.mod_eq_of_lt (by omega)]
  rw [this, Nat.cast_sub hc.le]

theorem pos_rsite (i N : ℕ) (μ : Fin 4) {x : Site (tr.size i N)} (hx : (coord x μ).val ≠ 0) :
    tr.pos i N (rsite μ x) = flipL (μ + 1) (tr.pos i N x) := by
  ext ν
  rw [flipL_apply, pos_apply, pos_apply, coord_rsite]
  by_cases h : ν = μ + 1
  · have e : ν - 1 = μ := by rw [h, add_sub_cancel_right]
    rw [if_pos e, if_pos h, coord_flip (by rw [e]; exact hx)]; ring
  · rw [if_neg fun e => h (by rw [← e, sub_add_cancel]), if_neg h]

/-- On the plane that is its own image the coordinate is at the end of the box. -/
theorem outside {i N : ℕ} {μ : Fin 4} {x : Site (tr.size i N)} (hx : (coord x μ).val = 0) {f : Test} (hf : InBox tr i f) :
    tr.pos i N x ∉ tsupport f := fun q => by
  have h := hf _ q (μ + 1)
  rw [pos_apply, add_sub_cancel_right, hx, ← tr.lattice_side i N] at h
  have ha := tr.a_pos N
  have : |tr.a N * (((0 : ℕ) : ℝ) - (tr.size i N : ℝ) / 2)| = (tr.size i N : ℝ) * tr.a N / 2 := by
    rw [Nat.cast_zero, zero_sub, abs_mul, abs_neg, abs_of_pos ha, abs_of_nonneg (by positivity)]; ring
  rw [this] at h
  exact lt_irrefl _ h

theorem inBox_flip {i : ℕ} {f g : Test} {μ : Fin 4} (h : ∀ x, g x = star (f (flipL μ x))) (hf : InBox tr i f) : InBox tr i g := by
  intro x hx ν
  have : tsupport g ⊆ flipL μ ⁻¹' tsupport f := by
    refine closure_minimal (fun y hy => subset_tsupport _ ?_) ((isClosed_tsupport _).preimage (flipL μ).continuous)
    rw [Function.mem_support, h] at hy
    exact fun q => hy (by rw [q, star_zero])
  have b := hf _ (this hx) ν
  rw [flipL_apply] at b
  split at b
  · rwa [abs_neg] at b
  · exact b

/-- **The reflected field with the reflected test function.** -/
theorem smear_refl (i N : ℕ) (μ : Fin 4) {G G' : List (Fin 4) →₀ Raw} (hG : ∀ γ, G' γ = sign μ γ • refl μ (G γ)) {f g : Test}
    (h : ∀ x, g x = star (f (flipL (μ + 1) x))) (hf : InBox tr i f) (U : Config (tr.size i N)) :
    (∑ x, (tr.a N ^ 4 : ℂ) • G'.sum fun γ P => profile γ g (tr.pos i N x) • polyAt (tr.a N) U x P) =
      mir (mirT μ) (∑ x, (tr.a N ^ 4 : ℂ) • G.sum fun γ P => profile γ f (tr.pos i N x) • polyAt (tr.a N) (rcfg μ U) x P) := by
  have hg : InBox tr i g := inBox_flip h hf
  rw [map_sum, ← Equiv.sum_comp (rsiteE μ) fun x => mir (mirT μ) ((tr.a N ^ 4 : ℂ) • G.sum fun γ P =>
    profile γ f (tr.pos i N x) • polyAt (tr.a N) (rcfg μ U) x P)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smulₛₗ]
  have c : (starRingEnd ℂ) (tr.a N ^ 4 : ℂ) = (tr.a N ^ 4 : ℂ) := by rw [map_pow, Complex.conj_ofReal]
  rw [c]
  congr 1
  have hs : G'.support ⊆ G.support := fun γ hγ => by
    rw [Finsupp.mem_support_iff] at hγ ⊢
    intro q; apply hγ; rw [hG, q, map_zero, smul_zero]
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp), Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  change _ = mir (mirT μ) (profile γ f (tr.pos i N (rsite μ x)) • _)
  rw [map_smulₛₗ, hG, map_smul]
  by_cases hx : (coord x μ).val = 0
  · have hx' : (coord (rsite μ x) μ).val = 0 := by rw [coord_rsite, if_pos rfl, neg_val_zero]; exact hx
    rw [profile_zero (outside hx hg), profile_zero (outside hx' hf)]; simp
  · rw [profile_flip h, pos_rsite i N μ hx, polyAt_refl μ _ U (by simp [rsgn, hx]), smul_smul]
    congr 1
    rw [starRingEnd_apply]
    linear_combination (star (profile γ f (flipL (μ + 1) (tr.pos i N x)))) * sign_sq μ γ

end LatticeMove
