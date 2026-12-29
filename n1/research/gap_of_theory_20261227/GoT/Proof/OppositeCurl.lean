import GoT.Compat
import GoT.Lib.Terms
import GoT.Stmt.LabelAlgebra
import GoT.Stmt.AdjointAlgebra
import GoT.Stmt.StaticField
import GoT.Stmt.OppositeCurl
import GoT.Sanity

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
namespace GoT
namespace OppositeCurl
variable {T : Theory}

/-- `der` from `dd` -/
theorem static_of_dd (V : T.L) (z : ∀ α β, T.dd α β V = 0) : T.Static V := by
  have a := z 0 0
  have b := z 0 1
  have c := z 1 0
  have d := z 1 1
  simp only [Theory.dd, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.smul_apply] at a b c d
  simp [tm, pauli] at a b c d
  intro μ
  fin_cases μ
  · change T.der 0 V = 0
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (1/2:ℂ) • a + (1/2:ℂ) • d
  · change T.der 1 V = 0
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (I/2:ℂ) • b + (I/2:ℂ) • c
  · change T.der 2 V = 0
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (-1/2:ℂ) • b + (1/2:ℂ) • c
  · change T.der 3 V = 0
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (I/2:ℂ) • a - (I/2:ℂ) • d

theorem opposite (L : Stmt.LabelAlgebra) (A : Stmt.AdjointAlgebra) (S : Stmt.StaticField) :
    Stmt.OppositeCurl := fun T h => by
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have r0 := h.rb_ne
  obtain ⟨inv, -, sdd, sδ, -⟩ := A T h
  have sinj (V) (z : T.star V = 0) : V = 0 := by rw [← inv V, z, map_zero]
  obtain ⟨c, hc⟩ := h.J_star
  have top (β) : T.star (T.bi (fun μ => T.Jb μ 1) β 1) = c • T.bi (fun μ => T.J μ 1) 1 β := by
    have := hc 1 β 1
    rw [← two_smul ℂ, ← two_smul ℂ, LinearMap.map_smulₛₗ, map_ofNat, smul_comm c] at this
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) this
  have c0 : c ≠ 0 := by
    rintro rfl
    have J0 (α β γ) : T.bi (fun μ => T.Jb μ γ) β α + T.bi (fun μ => T.Jb μ α) β γ = 0 :=
      sinj _ (by rw [hc, zero_smul])
    have R1 (α β β') : T.δb α (T.bi T.R β β') = (T.rb / 3 * epsd α β') • T.lam β := by
      rw [h.δbR]
      linear_combination (norm := module) (-1/2 : ℂ) • h.Jb_trace α β β' - (1/2 : ℂ) • J0 α β β'
    have an := (L T h).2.2.2.2.1
    have l0 (α β) : T.δb α (T.lam β) = 0 := by
      have e := an 0 1 (T.bi T.R β α)
      rw [R1, R1] at e
      fin_cases α <;> simpa [epsd, eps, r0] using e
    have st : T.Static T.φ := static_of_dd _ fun α β => by
      have m := (L T h).2.2.2.2.2.1 α β T.φ
      rw [(h.chiral β).1, map_zero, zero_add] at m
      have : T.δb β (T.δ α T.φ) = 0 := l0 β α
      rw [this] at m
      exact (smul_eq_zero.mp m.symm).resolve_left a0
    obtain ⟨v, hv⟩ := S T h _ st
    exact h.phi_not_constant ⟨v, fun f _ => hv f⟩
  have k0 : (3 / (2 * T.rb * T.a * epsd 0 1) : ℂ) ≠ 0 := by simp [epsd, eps, r0, a0]
  have e : T.star T.curl =
      (-(conj (3 / (2 * T.rb * T.a * epsd 0 1) : ℂ) * c)) • T.curlOpp := by
    simp only [Theory.curl, Theory.curlOpp, Theory.desc, map_sub, map_smul, LinearMap.map_smulₛₗ,
      sdd, top]
    module
  have n0 : -(conj (3 / (2 * T.rb * T.a * epsd 0 1) : ℂ) * c) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero ((map_ne_zero _).mpr k0) c0)
  refine ⟨⟨_, n0, e⟩, ?_⟩
  obtain ⟨B, hB, -, -, eB⟩ := h.curl_exact
  refine ⟨(-(conj (3 / (2 * T.rb * T.a * epsd 0 1) : ℂ) * c))⁻¹ • T.star (T.par B),
    Submodule.smul_mem _ _ (h.star_dim _ _ (h.rot_dim _ _ _ hB)), ?_⟩
  rw [map_smul, ← (sδ 0 B).2, ← eB, e, smul_smul, inv_mul_cancel₀ n0, one_smul]

end OppositeCurl

theorem Proof.OppositeCurl : Stmt.LabelAlgebra → Stmt.AdjointAlgebra → Stmt.StaticField → Stmt.OppositeCurl :=
  OppositeCurl.opposite

end GoT
