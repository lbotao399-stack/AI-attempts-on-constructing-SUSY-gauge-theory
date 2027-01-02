import WickBoundary
import ChargeCurrentBound

/-! # The supercurrent divergence on the vacuum

In yⱼ = ε(2-j) + t xⱼ, the time derivative of the test supplies
1/t and the Wick rotation supplies i. Multiplication by t leaves
coefficients i for μ = 3 and t for the other components. All agree
at t = i. The time factors for the external labels are removed before
testing the continued functions. -/
namespace Paper.WickStrip
open Filter MeasureTheory Complex LineDeriv
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "Test" => 𝓢(Space,ℂ)
variable {T : QuantumTheory} {z y : ℂ} {α : Fin 4}

def divergenceTest (T : QuantumTheory) (z y : ℂ) (α : Fin 4) : Prop :=
  ∀ (l : Field) (g f : Test), (∀ x ∈ tsupport g, ‖x‖ ≤ 1) →
    (∀ x ∈ tsupport f, ‖x‖ ≤ 1) →
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      ∑ μ : Fin 4, ∑ ρ, ∑ σ, ∑ β, ((if μ = 3 then I else (t:ℂ)) *
        (z • (diracGamma ρ * diracGamma σ * diracGamma μ) +
          y • (diracGamma μ * diracGamma ρ * diracGamma σ)) α β) *
        orderedIntegral T ![l,Field.strength ρ σ β] ![g,∂_{EuclideanSpace.single μ (1:ℝ)} f] ε t = 0

theorem divergence_pair (hw : IsWightman T) (h : divergenceTest T z y α)
    (l : Field) (g f : Test) (hg : ∀ x ∈ tsupport g, ‖x‖ ≤ 1)
    (hf : ∀ x ∈ tsupport f, ‖x‖ ≤ 1) :
    ⟪T.vacuum,T.field l g (∑ μ, T.supercurrent z y μ α (∂_{EuclideanSpace.single μ (1:ℝ)} f)
      ⟨T.vacuum,hw.vacuum_mem⟩)⟫_ℂ = 0 := by
  let L (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    ![l,Field.strength p.2.1 p.2.2.1 p.2.2.2]
  let H (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    ![g,∂_{EuclideanSpace.single p.1 (1:ℝ)} f]
  let C (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (t : ℂ) :=
    (if p.1 = 3 then I else t) * (z • (diracGamma p.2.1 * diracGamma p.2.2.1 * diracGamma p.1)
      + y • (diracGamma p.1 * diracGamma p.2.1 * diracGamma p.2.2.1)) α p.2.2.2
  have hs (p) (j : Fin 2) (x) (hx : x ∈ tsupport (H p j)) : ‖x‖ ≤ 1 := by
    fin_cases j
    · exact hg x hx
    · exact hf x (SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.single p.1 (1:ℝ)) f hx)
  have hc (p) : Differentiable ℂ (C p) := by
    by_cases hp : p.1 = 3 <;> simp only [C,hp,if_true,if_false] <;> fun_prop
  have he := boundary_identity hw L H hs C hc (by
    simpa only [L,H,C,Fintype.sum_prod_type] using h l g f hg hf)
  refine (mul_eq_zero.mp (show I * _ = 0 from ?_)).resolve_left I_ne_zero
  simpa only [L,H,C,Fintype.sum_prod_type,ite_self,List.ofFn_succ,List.ofFn_zero,
    QuantumTheory.word,List.foldr_cons,List.foldr_nil,QuantumTheory.supercurrent,
    LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,inner_sum,inner_smul_right,Finset.mul_sum,mul_assoc] using! he

theorem divergence_square (hw : IsWightman T) (h : divergenceTest T z y α)
    {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum) (f : Test)
    (hf : ∀ x ∈ tsupport f, ‖x‖ ≤ 1) :
    ‖((∑ μ, T.supercurrent z y μ α (∂_{EuclideanSpace.single μ (1:ℝ)} f) Ω : T.domain):T.H)‖^2 ≤ 0 := by
  have eq : Ω = ⟨T.vacuum,hw.vacuum_mem⟩ := Subtype.ext hΩ
  let D : T.domain := ∑ μ, T.supercurrent z y μ α (∂_{EuclideanSpace.single μ (1:ℝ)} f) Ω
  have ha (l : Field) (μ : Fin 4) :
      ⟪(T.field l (∂_{EuclideanSpace.single μ (1:ℝ)} f) Ω:T.H),D⟫_ℂ = 0 := by
    let g := ∂_{EuclideanSpace.single μ (1:ℝ)} f
    have hs : tsupport (chargeConjugateProfile g) ⊆ tsupport g := by
      apply closure_mono
      intro x hx hx'
      exact hx (by rw [chargeConjugateProfile_apply,hx',star_zero])
    rw [hw.adjoint _ g (chargeConjugateProfile g) _ _ (chargeConjugateProfile_apply g)]
    refine Finset.sum_eq_zero fun m _ => ?_
    apply mul_eq_zero_of_right
    unfold D
    rw [eq]
    exact divergence_pair hw h m _ f (fun x hx => hf x
      (SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.single μ (1:ℝ)) f (hs hx))) hf
  have hd (μ : Fin 4) :
      ⟪(T.supercurrent z y μ α (∂_{EuclideanSpace.single μ (1:ℝ)} f) Ω:T.H),D⟫_ℂ = 0 := by
    simp only [QuantumTheory.supercurrent,LinearMap.sum_apply,LinearMap.smul_apply,
      Submodule.coe_sum,Submodule.coe_smul_of_tower,sum_inner,inner_smul_left,ha,
      mul_zero,Finset.sum_const_zero]
  have hz : (D:T.H) = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    change ⟪((∑ μ, T.supercurrent z y μ α (∂_{EuclideanSpace.single μ (1:ℝ)} f) Ω :
      T.domain) : T.H),D⟫_ℂ = 0
    rw [Submodule.coe_sum,sum_inner]
    exact Finset.sum_eq_zero fun μ _ => hd μ
  change ‖(D:T.H)‖^2 ≤ 0
  simp [hz]

end
end Paper.WickStrip
