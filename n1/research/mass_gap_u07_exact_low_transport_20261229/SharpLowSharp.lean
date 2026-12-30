import XuGap.SharpLowLimit
import XuGap.SharpLowOutput

/-!
# Exact transport at the closed threshold

This version imposes no buffer and needs no separation of levels
at the edge. The input norm cap is necessary and sufficient.
-/

noncomputable section
open LinearMap XuGap.Sprint07
namespace XuGap.SharpLow

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
    {b : OrthonormalBasis ι ℂ E} {e : ι → ℝ} {q c : ℝ}
    {P : E →ₗ[ℂ] E}

theorem project_fix (x : E) : project b e q x = x ↔ Low b e q x := by
  constructor
  · intro h
    rw [← h]
    exact project_low b e q x
  · intro h
    apply b.repr.injective
    apply PiLp.ext
    intro i
    rw [project_coord]
    split
    · rfl
    next hi => exact (h i (lt_of_not_ge hi)).symm

theorem project_level {A : E →ₗ[ℂ] E} (ha : A.IsSymmetric)
    (he : ∀ i, A (b i) = (e i : ℂ) • b i) {t : ℝ} (ht : t ≤ q)
    {x : E} (hx : A x = (t : ℂ) • x) : Low b e q x := by
  apply (project_fix x).mp
  rw [project,eigenspace b e _ ha he hx,if_pos ht,Complex.ofReal_one,one_smul]

theorem Angle.projected (h : Angle b e q c P) (x : E) :
    ‖hidden P (project b e q x)‖^2 ≤ c^2 * ‖x‖^2 :=
  (h _ (project_low b e q x)).trans
    (mul_le_mul_of_nonneg_left ((project_orthogonal b e q).bound x) (sq_nonneg _))

variable [FiniteDimensional ℂ E] (hc : 0 < c) (hc' : c < 1)

theorem Angle.full (h : Angle b e q c P) {x : E} (hx : Low b e q x) :
    recover hc hc' P (project b e q) x = x :=
  reproduce hc hc' P _ h.projected x ((project_fix x).mpr hx)

theorem angle_iff_right (hp : Orthogonal P) (hc : 0 < c) (hc' : c < 1) :
    Angle b e q c P ↔ ∃ T : E →ₗ[ℂ] E,
      (∀ x, P (T x) = P x) ∧ (∀ x, T (P x) = T x) ∧
      (∀ x, Low b e q x → T x = x) ∧ (∀ x, (1-c^2) * ‖T x‖^2 ≤ ‖P x‖^2) := by
  constructor
  · intro h
    exact ⟨recover hc hc' P (project b e q),preserve hc hc' _ hp,same_input hc hc' _ hp,
      fun _ => h.full hc hc',norm_budget hc hc' _ hp⟩
  · rintro ⟨T,_,_,hf,hb⟩ x hx
    have h := hb x
    rw [hf x hx] at h
    linarith only [hp.norm_split x,h]

#print axioms XuGap.SharpLow.project_fix
#print axioms XuGap.SharpLow.project_level
#print axioms XuGap.SharpLow.Angle.projected
#print axioms XuGap.SharpLow.Angle.full
#print axioms XuGap.SharpLow.angle_iff_right

end XuGap.SharpLow
