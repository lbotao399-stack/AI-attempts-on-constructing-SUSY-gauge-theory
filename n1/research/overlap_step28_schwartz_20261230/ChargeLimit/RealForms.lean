import ChargeLimit.Averages
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Four real directions. The spinor parameter a has two complex
components and the coefficient of the adjoint is its complex conjugate. -/
noncomputable section
open scoped InnerProductSpace
namespace ChargeLimit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H}

abbrev WeylPair (D : Submodule ℂ H) := Fin 2 → D →ₗ[ℂ] H

def realForm (Q S : WeylPair D) (a : Fin 2 → ℂ) : D →ₗ[ℂ] H :=
  ∑ α, (a α • Q α + star (a α) • S α)

variable {Q S : WeylPair D} {F : Flow D}

lemma star_inner_eq (x y : H) : star ⟪x,y⟫_ℂ = ⟪y,x⟫_ℂ := inner_conj_symm _ _

lemma reverse_inner {P R : D →ₗ[ℂ] H}
    (h : ∀ u v : D, ⟪R u,(v:H)⟫_ℂ = ⟪(u:H),P v⟫_ℂ) (u v : D) :
    ⟪P u,(v:H)⟫_ℂ = ⟪(u:H),R v⟫_ℂ := by
  have he := congrArg (star : ℂ → ℂ) (h v u)
  simpa only [star_inner_eq] using he.symm

lemma real_symmetric (ha : ∀ α, ∀ b u : D, ⟪S α b,(u:H)⟫_ℂ = ⟪(b:H),Q α u⟫_ℂ)
    (a : Fin 2 → ℂ) (b u : D) :
    ⟪realForm Q S a b,(u:H)⟫_ℂ = ⟪(b:H),realForm Q S a u⟫_ℂ := by
  simp only [realForm,LinearMap.sum_apply,sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,ha,reverse_inner (ha α)]
  simp [add_comm]

lemma real_commutes (hQ : ∀ α, F.Commutes (Q α)) (hS : ∀ α, F.Commutes (S α))
    (a : Fin 2 → ℂ) : F.Commutes (realForm Q S a) := by
  intro t u
  simp only [realForm,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,
    map_sum,map_add,map_smul,hQ _ _ _,hS _ _ _]

def familyEnergy (Q S : WeylPair D) (u : D) :=
  ∑ α, (‖S α u‖^2 + ‖Q α u‖^2)

lemma individual (Q S : WeylPair D) (u : D) (α : Fin 2) :
    ‖S α u‖^2 + ‖Q α u‖^2 ≤ familyEnergy Q S u :=
  Finset.single_le_sum (f:=fun β => ‖S β u‖^2 + ‖Q β u‖^2)
    (fun _ _ => by positivity) (Finset.mem_univ α)

omit [InnerProductSpace ℂ H] in
lemma pair_square (x y : H) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans (by
    nlinarith [sq_nonneg (‖x‖-‖y‖)])

lemma real_square (Q S : WeylPair D) (a : Fin 2 → ℂ) (u : D) :
    ‖realForm Q S a u‖^2 ≤ 4 * (‖a 0‖^2 + ‖a 1‖^2) * familyEnergy Q S u := by
  let v (α : Fin 2) := a α • Q α u + star (a α) • S α u
  have hv (α : Fin 2) : ‖v α‖^2 ≤ 2 * ‖a α‖^2 * familyEnergy Q S u := by
    refine (pair_square _ _).trans ?_
    rw [norm_smul,norm_smul,norm_star,mul_pow,mul_pow]
    calc
      _ = 2 * ‖a α‖^2 * (‖S α u‖^2 + ‖Q α u‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (individual Q S u α) (by positivity)
  simp only [realForm,Fin.sum_univ_two,LinearMap.add_apply,LinearMap.smul_apply]
  refine (pair_square (v 0) (v 1)).trans ?_
  linarith [hv 0,hv 1]

/-- The real charges have the joint Clifford relation on the core.
Only forms appear, so the formula is valid before graph closure. -/
theorem real_clifford (M : Fin 2 → Fin 2 → D → D → ℂ)
    (h : ∀ α β u v, ⟪S α u,S β v⟫_ℂ + ⟪Q β u,Q α v⟫_ℂ = M α β u v)
    (hz : ∀ α β u v, ⟪S α u,Q β v⟫_ℂ + ⟪S β u,Q α v⟫_ℂ = 0)
    (a b : Fin 2 → ℂ) (u v : D) :
    ⟪realForm Q S a u,realForm Q S b v⟫_ℂ + ⟪realForm Q S b u,realForm Q S a v⟫_ℂ =
      ∑ α, ∑ β, (a α * star (b β) + b α * star (a β)) * M α β u v := by
  have hz' (α β : Fin 2) : ⟪Q α u,S β v⟫_ℂ + ⟪Q β u,S α v⟫_ℂ = 0 := by
    have he := congrArg (star : ℂ → ℂ) (hz β α v u)
    simpa only [star_add,star_inner_eq,star_zero] using he
  simp only [realForm,LinearMap.sum_apply,sum_inner]
  simp only [inner_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun α β => ⟪(b α • Q α + star (b α) • S α) u,
      (a β • Q β + star (a β) • S β) v⟫_ℂ)]
  simp only [add_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun α β => b α * star (a β) * M α β u v)]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,starRingEnd_apply,star_star]
  have he := h α β u v
  have hf := h β α u v
  have hg := hz α β u v
  have hj := hz' α β
  linear_combination a α * star (b β) * he + b β * star (a α) * hf +
    a α * b β * hg + star (a α) * star (b β) * hj

end ChargeLimit
