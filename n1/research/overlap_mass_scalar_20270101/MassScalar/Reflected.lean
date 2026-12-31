import MassScalar.Reduced

/-! The current-only calculations from LatticeDag.Action.variations_of_half and Recon.Quarter.J_dim_of_half, with their actual dependencies. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
namespace MassScalar

variable {T : Theory}

theorem variations (hf : Fields T) (inj : FieldInjective T) (m : MirrorT T) (h : LocalT T) (ss : ∀ V, T.star (T.star V) = V) (par_R : ∀ μ, T.par (T.R μ) = T.R μ) (par_φ : T.par T.φb = T.φb)
    (par_J : ∀ μ α, T.par (T.J μ α) = -T.J μ α) (par_star : ∀ V, T.par (T.star V) = T.star (T.par V))
    (sv : ∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V))) : ∃ rb, CurrentVariationsT (withNumbers T T.a T.r rb) := by
  obtain ⟨c, c0, hc⟩ := m.φ
  have pp : ∀ V, T.par (T.par V) = V := Xi.par_par
  have svb (α V) : T.star (T.δb α V) = T.δ α (T.star (T.par V)) := by
    have := congrArg T.star (sv α (T.star (T.par V)))
    rw [ss, par_star, ss, pp, ← par_star] at this
    rw [← this, par_star]
  have c' : T.star T.φb = (conj c)⁻¹ • T.φ := by
    have := congrArg T.star hc
    rw [ss, LinearMap.map_smulₛₗ] at this
    rw [this, smul_smul, inv_mul_cancel₀ (by simpa using c0), one_smul]
  have sl (β) : T.star (T.lamb β) = (conj c)⁻¹ • T.lam β := by rw [Theory.lamb, svb, par_φ, c', map_smul, Theory.lam]
  have sR (a b) : T.star (T.bi T.R a b) = T.bi T.R b a := star_bi m.R a b
  have sJ (α a b) : T.star (T.bi (fun μ => T.J μ α) a b) = -T.bi (fun μ => T.Jb μ α) b a := by
    rw [star_bi (Y := fun μ => -T.Jb μ α) (fun μ => by rw [m.J, smul_neg])]
    simp [Theory.bi, Finset.sum_neg_distrib]
  have pR (a b) : T.par (T.bi T.R a b) = T.bi T.R a b := by simp only [Theory.bi, map_sum, map_smul, par_R]
  have ce (a b) : conj (eps a b) = eps a b := by unfold eps; split_ifs <;> simp
  refine ⟨conj T.r * (conj c)⁻¹, ?_⟩
  refine ⟨h.δR, fun α β β' => ?_, h.J_trace, fun α β β' => ?_, h.δbJ, fun α μ α' => ?_⟩
  · have e := congrArg T.star (h.δR α β' β)
    rw [sv, pR, sR, map_sub, sJ, LinearMap.map_smulₛₗ, sl, smul_smul] at e
    refine e.trans ?_
    simp only [map_mul, map_div₀, Complex.conj_ofNat, ce, epsd]
    change _ = -T.bi (fun μ => T.Jb μ α) β β' + (4 * (conj T.r * (conj c)⁻¹) / 3 * -eps α β') • T.lam β
    module
  · have e := congrArg T.star (h.J_trace α β' β)
    rw [map_sub, sJ, sJ, LinearMap.map_smulₛₗ, sl, smul_smul] at e
    simp only [map_mul, Complex.conj_ofNat, ce] at e
    change T.bi (fun μ => T.Jb μ α) β β' - T.bi (fun μ => T.Jb μ β') β α = (2 * (conj T.r * (conj c)⁻¹) * epsd α β') • T.lam β
    rw [← neg_inj, epsd, neg_sub, ← sub_eq_zero]
    rw [← sub_eq_zero] at e
    rw [← e]
    module
  · have e := congrArg T.star (h.δbJ α μ α')
    rw [svb, par_J, map_neg, m.J, neg_neg, map_smul] at e
    have e := congrArg (fun V => sg μ • V) e
    simp only [smul_smul, sg_sq, one_smul] at e
    change T.δ α (T.Jb μ α') = (T.a : ℂ) • ∑ ν, tm ν α α' • (T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)
    rw [e, LinearMap.map_smulₛₗ, Complex.conj_ofReal, smul_comm]
    congr 1
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [LinearMap.map_smulₛₗ, map_add, map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, m.Θ, star_C1 hf inj m, star_C3 hf inj m, tm_conj]
    simp only [map_div₀, map_one, Complex.conj_ofNat]
    have q : sg μ * (sg ν * tm ν α α' * (sg μ * sg ν)) = tm ν α α' := by
      linear_combination tm ν α α' * (sg ν * sg ν) * sg_sq μ + tm ν α α' * sg_sq ν
    simp only [smul_add, smul_sub, smul_neg, smul_smul]
    rw [show sg μ * (sg ν * tm ν α α' * (1 / 2 * (sg μ * sg ν))) = tm ν α α' * (1 / 2) by linear_combination (1 / 2 : ℂ) * q,
      show sg μ * (sg ν * tm ν α α' * (1 / 4 * (sg μ * sg ν))) = tm ν α α' * (1 / 4) by linear_combination (1 / 4 : ℂ) * q, q, sub_eq_add_neg]


theorem current_dimension {T : Theory} {a : ℝ} {r : ℂ} (h : LocalT (Action.withNumbers T a r 0)) (φb : T.φb ∈ T.dim 6) (Rd : ∀ μ, T.R μ ∈ T.dim 6)
    (d : ∀ α k, ∀ V ∈ T.dim k, T.δ α V ∈ T.dim (k + 1) ∧ T.δb α V ∈ T.dim (k + 1)) (μ γ) : T.J μ γ ∈ T.dim 7 := by
  refine LatticeDag.Charges.mem_of_components (X := fun μ => T.J μ γ) _ (fun β β' => ?_) μ
  have e : T.δ γ (T.bi T.R β β') = T.bi (fun μ => T.J μ γ) β β' - (4 * r / 3 * eps γ β) • T.lamb β' := h.δR γ β β'
  change T.bi (fun μ => T.J μ γ) β β' ∈ _
  rw [← sub_add_cancel (T.bi (fun μ => T.J μ γ) β β') ((4 * r / 3 * eps γ β) • T.lamb β'), ← e]
  exact add_mem (d γ 6 _ (LatticeDag.Charges.bi_mem _ Rd _ _)).1 (Submodule.smul_mem _ _ (d β' 6 _ φb).2)

end MassScalar

#print axioms MassScalar.variations
#print axioms MassScalar.current_dimension
