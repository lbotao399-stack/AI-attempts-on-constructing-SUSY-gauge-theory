import SlotPair
import FourMissing

/-!
# Paired columns from the actual four-dimensional missing subspace

Normalize in the site sum. The second column is chosen perpendicular
to the first quaternionic line, with no continuity of a frame in
the lattice links.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem unit_in (S : Submodule ℂ E) [FiniteDimensional ℂ S]
    (hs : 0 < finrank ℂ S) : ∃ u ∈ S, ‖u‖ = 1 := by
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hs
  have he : (x:E) ≠ 0 := by exact_mod_cast hx
  refine ⟨(‖(x:E)‖ : ℂ)⁻¹ • (x:E), S.smul_mem _ x.prop, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]

theorem two_lines (S : Submodule ℂ E) (dim : finrank ℂ S = 4)
    (J : E → E) (stable : ∀ u ∈ S, J u ∈ S) :
    ∃ u ∈ S, ∃ v ∈ S, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪v,u⟫_ℂ = 0 ∧ ⟪v,J u⟫_ℂ = 0 := by
  classical
  obtain ⟨u,hu,eu⟩ := unit_in S (by omega)
  let R : Submodule ℂ E := Submodule.span ℂ {u,J u}
  have le : R ≤ S := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact stable _ hu
  have h : finrank ℂ R ≤ 2 := by
    refine (finrank_span_le_card (R := ℂ) ({u,J u} : Set E)).trans ?_
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have r := finrank_add_inf_finrank_orthogonal le
  obtain ⟨v,hv,ev⟩ := unit_in (Rᗮ ⊓ S) (by omega)
  have a := (R.mem_orthogonal' v).mp hv.1
  exact ⟨u,hu,v,hv.2,eu,ev,a _ (Submodule.subset_span (by simp)),
    a _ (Submodule.subset_span (by simp))⟩

abbrev Grid (ι E : Type*) [Fintype ι] := PiLp 2 (fun _ : ι => E)
variable {ι : Type*} [Fintype ι]

def asSite : Grid ι E ≃ₗ[ℂ] (ι → E) := WithLp.linearEquiv 2 ℂ (ι → E)

def gridJ (J : E → E) (u : Grid ι E) : Grid ι E := asSite.symm (partner J (asSite u))

omit [FiniteDimensional ℂ E] in
theorem gridJ_apply (J : E → E) (u : Grid ι E) (i : ι) :
    (gridJ J u) i = -J (u i) := rfl

omit [FiniteDimensional ℂ E] in
theorem grid_inner (u v : Grid ι E) :
    coeff 1 (asSite u) (asSite v) = ⟪u,v⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [coeff, Pi.one_apply, Complex.ofReal_one, one_mul]
  rfl

omit [FiniteDimensional ℂ E] in
theorem grid_norm (u : Grid ι E) : weight 1 (asSite u) = ‖u‖^2 := by
  rw [unit_weight, PiLp.norm_sq_eq_of_L2]
  rfl

open XuGap.ActualFiniteSU2OverlapU01 (Site advance)
variable {n : ℕ} [NeZero n]

def measuredPair (S : Submodule ℂ (Grid (Site n) E)) (J : E → E) (K : ℕ) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪v,u⟫_ℂ = 0 ∧ ⟪v,gridJ J u⟫_ℂ = 0 ∧
    ∃ b : ℝ, slotPair (gridProbe n 0 K) (gridProbe n Real.pi K)
      (asSite u) (asSite (gridJ J u)) (asSite v) (asSite (gridJ J v)) = (b:ℂ) ∧
      1/32 ≤ b ∧ ∀ err : ℂ, ‖err‖ ≤ 1/64 → 1/64 ≤ ((b:ℂ) + err).re

theorem measuredPair_of_four (S : Submodule ℂ (Grid (Site n) E)) (dim : finrank ℂ S = 4)
    (T : Site n → E → E) (isom : ∀ i x, ‖T i x‖ = ‖x‖) {C : ℝ} (hC : 0 < C)
    (grad : ∀ a ∈ S, (n:ℝ)^2 * (∑ i, ‖T i (a (advance i 0)) - a i‖^2) ≤ C^2 * ‖a‖^2)
    {k K : ℕ} (side : n = 4*k*K) (scale : 6*C ≤ K)
    (J : E → E) (anti : ∀ x y, ⟪J x,J y⟫_ℂ = star ⟪x,y⟫_ℂ) (sq : ∀ x, J (J x) = -x)
    (stable : ∀ u ∈ S, gridJ J u ∈ S) : measuredPair S J K := by
  obtain ⟨u,hu,v,hv,eu,ev,pu,pu'⟩ := two_lines S dim (gridJ J) stable
  refine ⟨u,hu,v,hv,eu,ev,pu,pu',?_⟩
  let R := S.map asSite.toLinearMap
  have inc : ∀ a ∈ S, asSite a ∈ R := fun a ha => ⟨a,ha,rfl⟩
  have grad' (y) (hy : y ∈ R) : (n:ℝ)^2 * (∑ i, ‖T i (y (advance i 0)) - y i‖^2) ≤
      C^2 * ∑ i, ‖y i‖^2 := by
    obtain ⟨a,ha,rfl⟩ := hy
    have t := grad a ha
    rw [PiLp.norm_sq_eq_of_L2] at t
    exact t
  have hcross : coeff 1 (partner J (asSite v)) (asSite u) = 0 := by
    have a := (partner_cross J anti sq 1 (asSite v) (asSite u)).2
    have b : coeff 1 (partner J (asSite u)) (asSite v) = 0 := by
      change coeff 1 (asSite (gridJ J u)) (asSite v) = 0
      rw [grid_inner]
      exact inner_eq_zero_symm.mp pu'
    rw [a,b,neg_zero]
  exact grid_pair_margin R T isom hC grad' side scale J anti sq (asSite u) (asSite v)
    (inc _ hu) (inc _ hv) (inc _ (stable _ hv)) (by rw [grid_norm,eu,one_pow])
    (by rw [grid_norm,ev,one_pow]) (by rw [grid_inner,pu]) hcross

/-- The same perturbed projection supplies the exact four-dimensional
space, its complement estimate, and a strictly positive ordered read. -/
theorem finite_band_pair (P F G A B : Submodule ℂ (Grid (Site n) E))
    (plus : A ≤ P) (minus : B ≤ Pᗮ)
    (six : finrank ℂ A = 6) (two : finrank ℂ B = 2)
    {c ε : ℝ} (hε : 0 ≤ ε) (hs : ε ≤ 1/2) (sep : 2*ε < c)
    (hp : ∀ u ∈ Aᗮ ⊓ P, c * ‖u‖ ≤ ‖F.orthogonalProjection u‖)
    (hm : ∀ u ∈ Bᗮ ⊓ Pᗮ, c * ‖u‖ ≤ ‖Fᗮ.orthogonalProjection u‖)
    (lp : ∀ u ∈ A, ‖F.orthogonalProjection u‖ ≤ ε * ‖u‖)
    (lm : ∀ u ∈ B, ‖Fᗮ.orthogonalProjection u‖ ≤ ε * ‖u‖)
    (near : ∀ x : Grid (Site n) E, x ≠ 0 →
      ‖(F.orthogonalProjection x : Grid (Site n) E) - G.orthogonalProjection x‖ < ‖x‖)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (lift : ∀ w ∈ Pᗮ, δ * ‖w‖ ≤ ‖Gᗮ.orthogonalProjection w‖)
    (T : Site n → E → E) (isom : ∀ i x, ‖T i x‖ = ‖x‖) {C : ℝ} (hC : 0 < C)
    (grad : ∀ a ∈ Gᗮ ⊓ P, (n:ℝ)^2 * (∑ i, ‖T i (a (advance i 0)) - a i‖^2) ≤ C^2 * ‖a‖^2)
    {k K : ℕ} (side : n = 4*k*K) (scale : 6*C ≤ K)
    (J : E → E) (anti : ∀ x y, ⟪J x,J y⟫_ℂ = star ⟪x,y⟫_ℂ) (sq : ∀ x, J (J x) = -x)
    (stable : ∀ u ∈ Gᗮ ⊓ P, gridJ J u ∈ Gᗮ ⊓ P) :
    finrank ℂ G + 4 = finrank ℂ P ∧ finrank ℂ ↥(Gᗮ ⊓ P) = 4 ∧
    Function.Injective (plusRead P G) ∧ LinearMap.range (plusRead P G) = (Gᗮ ⊓ P)ᗮ ⊓ P ∧
    (∀ u ∈ (Gᗮ ⊓ P)ᗮ ⊓ P, δ/2 * ‖u‖ ≤ ‖G.orthogonalProjection u‖) ∧
    measuredPair (Gᗮ ⊓ P) J K := by
  have r := six_two_rank P F A B plus minus six two hε hs sep hp hm lp lm
  rw [nearby_projection_rank F G near] at r
  have h := four_missing P G hd hd' lift r
  exact ⟨r,h,read_injective P G hd hd' lift,read_range P G,reduced_lower P G hd hd' lift,
    measuredPair_of_four _ h T isom hC grad side scale J anti sq stable⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.unit_in
#print axioms XuGap.MagneticGrid.two_lines
#print axioms XuGap.MagneticGrid.gridJ_apply
#print axioms XuGap.MagneticGrid.grid_inner
#print axioms XuGap.MagneticGrid.grid_norm
#print axioms XuGap.MagneticGrid.measuredPair_of_four
#print axioms XuGap.MagneticGrid.finite_band_pair
