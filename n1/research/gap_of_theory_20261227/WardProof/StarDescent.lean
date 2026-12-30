import GoT.Stmt.DescentForm
import GoT.Stmt.AdjointAlgebra
import GoT.Stmt.AxialReal
import GoT.Stmt.LabelAlgebra
import GoT.Stmt.RotationCovariance
import WardLib.LabelBasics
import WardDag.StarDescent
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT.WardProof.StarDescent
open GoT WardLib
variable {T : Theory}

theorem tm_dual (α α' γ γ' : Fin 2) :
    ∑ ν, tm ν α α' * conj (tm ν γ γ') = if α = γ ∧ α' = γ' then 2 else 0 := by
  fin_cases α <;> fin_cases α' <;> fin_cases γ <;> fin_cases γ' <;>
    simp [tm, pauli, Fin.sum_univ_four, Complex.ext_iff] <;> norm_num

theorem tm_dual' (μ ν : Fin 4) :
    ∑ α, ∑ α', conj (tm μ α α') * tm ν α α' = if μ = ν then 2 else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [tm, pauli, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

/-- `V_μ` from its bispinor. -/
theorem of_bi (V : Fin 4 → T.L) (μ) : V μ = (1/2 : ℂ) • ∑ α, ∑ α', conj (tm μ α α') • T.bi V α α' := by
  have : ∑ α, ∑ α', conj (tm μ α α') • T.bi V α α' = ∑ ν, (∑ α, ∑ α', conj (tm μ α α') * tm ν α α') • V ν := by
    simp only [Theory.bi, Fin.sum_univ_two, Fin.sum_univ_four]
    module
  rw [this]
  simp only [tm_dual', ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul]
  norm_num

theorem bi_abar (β β') : T.bi T.abar β β' = (3 / (2 * T.r * T.a)) • T.δ 1 (T.bi T.R β β') := by
  simp only [Theory.bi, Theory.abar, map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem bi_der (V) (β β') : T.bi (fun μ => T.der μ V) β β' = T.dd β β' V := by
  simp [Theory.bi, Theory.dd]

theorem abar_desc (L : Stmt.LabelAlgebra) (h : Core T) (β β') :
    T.δ 0 (T.bi T.abar β β') = T.dd β β' T.φb := by
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have r0 := h.r_ne
  have an := (L T h).2.2.2.1
  have mx (β β') : T.δ β (T.lamb β') = (T.a : ℂ) • T.dd β β' T.φb := by
    have := (L T h).2.2.2.2.2.1 β β' T.φb
    rwa [(h.chiral β).2, map_zero, add_zero] at this
  have key : T.δ 0 (T.δ 1 (T.bi T.R β β')) = (2 * T.r / 3) • (T.a : ℂ) • T.dd β β' T.φb := by
    have d : T.δ 1 (T.bi T.R 0 β') - T.δ 0 (T.bi T.R 1 β') = (2 * T.r / 3) • T.lamb β' := by
      rw [h.δR, h.δR]
      have t := h.J_trace 1 0 β'
      simp only [eps] at t ⊢
      norm_num at t ⊢
      linear_combination (norm := module) t
    have sq (α V) : T.δ α (T.δ α V) = 0 := by
      have := an α α V
      rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at this
    rw [← mx]
    fin_cases β
    · have := congrArg (T.δ 0) d
      rw [map_sub, sq, sub_zero, map_smul] at this
      exact this
    · have := congrArg (T.δ 1) d
      rw [map_sub, sq, map_smul] at this
      have k := an 0 1 (T.bi T.R 1 β')
      change T.δ 0 (T.δ 1 (T.bi T.R 1 β')) = _ • T.δ 1 _
      rw [← this]
      linear_combination (norm := module) k
  rw [bi_abar, map_smul, key, smul_smul, smul_smul]
  convert one_smul ℂ _ using 2
  field_simp
  ring

/-- A two-tensor from its bispinor. -/
theorem bi2_of (bs : Fin 2 → Fin 2 → Fin 2 → Fin 2 → T.L) (α α' β β') :
    T.bi2 (fun ν μ => (1/4 : ℂ) • ∑ α, ∑ α', ∑ β, ∑ β', (conj (tm ν α α') * conj (tm μ β β')) • bs α α' β β')
      α α' β β' = bs α α' β β' := by
  have : T.bi2 (fun ν μ => (1/4 : ℂ) • ∑ α, ∑ α', ∑ β, ∑ β', (conj (tm ν α α') * conj (tm μ β β')) • bs α α' β β')
      α α' β β' = (1/4 : ℂ) • ∑ γ, ∑ γ', ∑ δ, ∑ δ',
      ((∑ ν, tm ν α α' * conj (tm ν γ γ')) * (∑ μ, tm μ β β' * conj (tm μ δ δ'))) • bs γ γ' δ δ' := by
    simp only [Theory.bi2, Fin.sum_univ_two, Fin.sum_univ_four]
    module
  rw [this]
  simp only [tm_dual, ite_and, mul_ite, ite_mul, zero_mul, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_const_zero, Finset.sum_ite_irrel, smul_smul]
  norm_num

end GoT.WardProof.StarDescent

namespace GoT
open WardLib WardProof.StarDescent in
theorem WardProof.StarDescent (DF : Stmt.DescentForm) (AA : Stmt.AdjointAlgebra) (AR : Stmt.AxialReal)
    (L : Stmt.LabelAlgebra) (_ : Stmt.RotationCovariance) : Ward.StarDescent := fun T h => by
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have pR (α β) : T.par (T.bi T.R α β) = T.bi T.R α β := by
    rw [Theory.par, h.R_vector]
    fin_cases α <;> fin_cases β <;> simp [Fin.sum_univ_two, ← Matrix.SpecialLinearGroup.coe_inv, inv_neg_one, -Matrix.SpecialLinearGroup.coe_inv]
  have pRμ (μ) : T.par (T.R μ) = T.R μ := by
    rw [of_bi T.R μ]; simp only [map_smul, map_sum, pR]
  refine ⟨fun μ => ⟨Submodule.smul_mem _ _ (h.δ_dim _ _ _ (h.R_dim μ)).1, ?_, ?_⟩, ?_⟩
  · rw [Theory.abar, map_smul, ((L T h).2.1 _ _).1, pRμ, smul_neg]
  · rw [of_bi T.abar μ, of_bi (fun μ => T.der μ T.φb) μ]
    simp only [map_smul, map_sum, abar_desc L h, bi_der]
  obtain ⟨inv, -, sdd, sδ, sr⟩ := AA T h
  obtain ⟨-, -, b, bd, be, ba, br⟩ := DF T h
  have k0 : conj (-(3 / (2 * T.rb * T.a * epsd 0 1)) : ℂ) ≠ 0 := by
    simp [epsd, eps, h.rb_ne, a0]
  set κ : ℂ := -(3 / (2 * T.rb * T.a * epsd 0 1)) with hκ
  set k : ℂ := (3 / (2 * T.r * T.a)) / conj κ with hk
  have sa (β β') : T.bi T.abar β' β = k • T.star (T.aform β β') := by
    rw [bi_abar, Theory.aform, ← hκ, LinearMap.map_smulₛₗ, (sδ _ _).2, pR, AR T h, smul_smul, hk,
      div_mul_cancel₀ _ k0]
  let bs : Fin 2 → Fin 2 → Fin 2 → Fin 2 → T.L := fun α α' β β' => (-k) • T.star (T.par (b α' α β' β))
  let B : Fin 4 → Fin 4 → T.L := fun ν μ => (1/4 : ℂ) • ∑ α, ∑ α', ∑ β, ∑ β',
    (conj (tm ν α α') * conj (tm μ β β')) • bs α α' β β'
  have bse (α α' β β') : T.dd α α' (T.bi T.abar β β') - T.dd β β' (T.bi T.abar α α') = T.δ 0 (bs α α' β β') := by
    have := congrArg T.star (be α' α β' β)
    rw [map_sub, sdd, sdd, (sδ _ _).2] at this
    rw [sa, sa, map_smul, map_smul]
    simp only [bs, map_smul]
    rw [← this]; module
  have bB (α α' β β') : T.bi2 B α α' β β' = bs α α' β β' := bi2_of bs α α' β β'
  refine ⟨B, fun ν μ => ⟨?_, ?_, ?_⟩, ?_⟩
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
      Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (h.star_dim _ _ (h.rot_dim _ _ _ (bd _ _ _ _)))))
  · have e (α α' β β') : bs β β' α α' = -bs α α' β β' := by
      simp only [bs]; rw [ba, map_neg, map_neg, smul_neg]
    simp only [B, Fin.sum_univ_two]
    simp only [e 0 0 0 1, e 0 0 1 0, e 0 0 1 1, e 0 1 1 0, e 0 1 1 1, e 1 0 1 1]
    have z (α α') : bs α α' α α' = 0 := by
      have := e α α' α α'
      have : (2:ℂ) • bs α α' α α' = 0 := by rw [two_smul]; nth_rw 1 [this]; simp
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    simp only [z]
    module
  · have e : T.der ν (T.abar μ) - T.der μ (T.abar ν) = (1/4 : ℂ) • ∑ α, ∑ α', ∑ β, ∑ β',
        (conj (tm ν α α') * conj (tm μ β β')) •
          (T.dd α α' (T.bi T.abar β β') - T.dd β β' (T.bi T.abar α α')) := by
      have D (ν V) : T.der ν V = (1/2 : ℂ) • ∑ α, ∑ α', conj (tm ν α α') • T.dd α α' V := by
        have := of_bi (T := T) (fun μ => T.der μ V) ν
        simpa only [bi_der] using this
      rw [D ν, D μ, of_bi T.abar μ, of_bi T.abar ν]
      simp only [Fin.sum_univ_two, map_smul, map_add]
      module
    rw [e]
    simp only [bse, B, map_smul, map_sum]
  · intro z A A2 hA α α' β β'
    simp only [bB, bs, map_smul]
    have hc1 : ((Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A)).1 = A.1.map conj := rfl
    have hc2 : ((Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A2)).1 = A2.1.map conj := rfl
    set A' := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A
    set B' := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A2
    have s := sr B' A' A2 A (T.par (b α' α β' β)) (by rw [hc2]; ext i j; simp) (by rw [hc1]; ext i j; simp)
    rw [← s, ← par_rot, br (conj z) B' A' (by rw [hc1, hA]; ext i j; fin_cases i <;> fin_cases j <;> simp)]
    have i1 (i j) : (A'⁻¹).1 i j = conj ((A⁻¹).1 i j) := by
      simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hc1]
      fin_cases i <;> fin_cases j <;> simp
    have i2 (i j) : (B'⁻¹).1 i j = conj ((A2⁻¹).1 i j) := by
      simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hc2]
      fin_cases i <;> fin_cases j <;> simp
    simp only [i1, i2, map_add, map_sum, map_smul, LinearMap.map_smulₛₗ, map_mul, map_pow, conj_conj, Fin.sum_univ_two]
    module
end GoT
