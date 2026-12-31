import ChargeLimit.CompactVectors
import ChargeLimit.TargetLimits
import ChargeLimit.RealForms

/-! All products below are products in an endomorphism algebra.
The mixed anticommutator, contracted with the Pauli matrices, proves
invariance under each physical momentum, with its given normalization. -/
noncomputable section
open Paper Matrix
open scoped InnerProductSpace
namespace ChargeLimit.Physical.CompactVectors
variable {T : QuantumTheory} (W : IsWightman T) (a : Supersymmetry T)

abbrev EndD (W : IsWightman T) := Module.End ℂ (space (kin W))

def Q (α : Fin 2) : EndD W :=
  ((a.Q α).comp (incl (kin W))).codRestrict _ fun x =>
    charge W (FromTarget.direct_limit a α) (a.vacuum α _ rfl).1 (incl_mem x)

def S (α : Fin 2) : EndD W :=
  ((a.Qstar α).comp (incl (kin W))).codRestrict _ fun x =>
    charge W (FromTarget.opposite_limit (base W) a α) (a.vacuum α _ rfl).2 (incl_mem x)

lemma adj (α : Fin 2) (x y : space (kin W)) :
    ⟪(S W a α x:T.H),(y:T.H)⟫_ℂ = ⟪(x:T.H),(Q W a α y:T.H)⟫_ℂ :=
  a.adjoint α (incl _ x) (incl _ y)

lemma adj' (α : Fin 2) (x y : space (kin W)) :
    ⟪(Q W a α x:T.H),(y:T.H)⟫_ℂ = ⟪(x:T.H),(S W a α y:T.H)⟫_ℂ :=
  reverse_inner (a.adjoint α) (incl _ x) (incl _ y)

lemma test_eq (A B : EndD W)
    (h : ∀ x y : space (kin W), ⟪(x:T.H),(A y:T.H)⟫_ℂ = ⟪(x:T.H),(B y:T.H)⟫_ℂ) :
    A = B := by
  ext y
  exact (dense W).eq_of_inner_right ℂ fun u hu => h ⟨u,hu⟩ y

theorem pure (α β : Fin 2) :
    Q W a α * Q W a β + Q W a β * Q W a α = 0 := by
  apply test_eq W
  intro x y
  rw [LinearMap.add_apply,Submodule.coe_add,inner_add_right,Module.End.mul_apply,
    Module.End.mul_apply,← adj W a α x,← adj W a β x,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]
  exact a.algebra_zero α β (incl _ x) (incl _ y)

theorem pure_star (α β : Fin 2) :
    S W a α * S W a β + S W a β * S W a α = 0 := by
  apply test_eq W
  intro x y
  rw [LinearMap.add_apply,Submodule.coe_add,inner_add_right,Module.End.mul_apply,
    Module.End.mul_apply,← adj',← adj',← adj',← adj',← inner_add_left,
    ← Submodule.coe_add,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]
  change ⟪((Q W a β * Q W a α + Q W a α * Q W a β) x:T.H),(y:T.H)⟫_ℂ = 0
  rw [pure,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_left]

def cross (α β : Fin 2) : EndD W := Q W a α * S W a β + S W a β * Q W a α

theorem cross_inner (α β : Fin 2) (x y : space (kin W)) :
    ⟪(x:T.H),(cross W a α β y:T.H)⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪(x:T.H),T.momentum μ y⟫_ℂ := by
  rw [cross,LinearMap.add_apply,Submodule.coe_add,inner_add_right,Module.End.mul_apply,
    Module.End.mul_apply,← adj W a α x,← adj' W a β x]
  exact a.algebra α β (incl _ x) (incl _ y)

theorem extract_component (i : Fin 4) (f : Fin 4 → ℂ) (g : Fin 2 → Fin 2 → ℂ)
    (h : ∀ α β, g α β = 2 * ∑ μ, sigma μ α β * f μ) :
    (∑ β, ∑ α, (sigma i β α / 4) * g α β) = f i := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of g
  have hm : M = (2:ℂ) • ∑ μ, f μ • sigma μ := by
    ext α β
    change g α β = _
    simp only [h,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
    exact congrArg (fun z : ℂ => 2*z) (Finset.sum_congr rfl fun μ _ => mul_comm _ _)
  have ht : (∑ β, ∑ α, (sigma i β α / 4) * g α β) = Matrix.trace (sigma i * M) / 4 := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
  rw [ht,hm]
  simp [Matrix.mul_sum,Matrix.trace_sum,Matrix.trace_smul,Frames.trace_sigma]
  ring

def P (μ : Fin 4) : EndD W :=
  ∑ β, ∑ α, (sigma μ β α / 4) • cross W a α β

/-- No regularity of an unbounded field acting on a differentiable
orbit is needed to infer that the momentum preserves this space. -/
theorem P_value (μ : Fin 4) (y : space (kin W)) :
    (P W a μ y:T.H) = T.momentum μ y := by
  apply (dense W).eq_of_inner_right ℂ
  intro x hx
  simp only [P,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul,
    inner_sum,inner_smul_right]
  exact extract_component μ _ _ (fun α β => cross_inner W a α β ⟨x,hx⟩ y)

theorem momentum_invariant (μ : Fin 4) {x : T.H} (hx : x ∈ space (kin W))
    (a : Supersymmetry T) : T.momentum μ x ∈ space (kin W) := by
  rw [← P_value W a μ (⟨x,hx⟩ : space (kin W))]
  exact Subtype.property _

theorem mixed (α β : Fin 2) :
    Q W a α * S W a β + S W a β * Q W a α =
      (2:ℂ) • ∑ μ, sigma μ α β • P W a μ := by
  apply test_eq W
  intro x y
  refine (cross_inner W a α β x y).trans ?_
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,Submodule.coe_sum,Submodule.coe_smul,
    inner_sum,inner_smul_right,P_value]

end ChargeLimit.Physical.CompactVectors
