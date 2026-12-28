import LocalBounds.ShellSeries
/-! Finite lists of Wilson coefficients and finite-dimensional
approximants are equivalent. Spectators need only see pointwise
convergence. Coefficients may be singular, so only convergent
multipliers of the remainder are used. -/
noncomputable section
open Filter Topology Set TensorProduct
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups TensorProduct
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {U V W I : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {R : RotationFields V} {F : RotationTests U} {A : SL2 →* (V ≃ₗ[ℂ] V)}

variable {P : Separated I V} {X Y : ℕ → I → ℂ}

theorem Compose.finite_shell_series (P : Separated I V)
    (L : shellReadings U V I) :
    shellSeries P L ↔ ∀ g x O, finiteShell P (fun n j => L n g x O j) := by
  constructor
  · intro series g x O
    obtain ⟨m,a,c,rem⟩ := series g x O
    let S := Submodule.span ℂ (Set.range a)
    refine ⟨S,FiniteDimensional.span_of_finite ℂ (Set.finite_range a),
      fun n => ⟨∑ i, c i n • a i,S.sum_mem fun i _ =>
        S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))⟩,?_⟩
    intro j
    simpa only [map_sum,map_smul,smul_eq_mul] using rem j
  · intro finite g x O
    obtain ⟨E,hE,Y,rem⟩ := finite g x O
    letI := hE
    let b := Module.finBasis ℂ E
    refine ⟨Module.finrank ℂ E,fun i => (b i : V),fun i n => b.repr (Y n) i,?_⟩
    intro j
    refine (rem j).congr' (Eventually.of_forall fun n => ?_)
    have e := congrArg ((P.eval j).comp E.subtype) (b.sum_repr (Y n))
    simp only [map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply,Submodule.subtype_apply] at e
    exact congrArg (fun t => L n g x O j - t) e.symm

theorem Compose.finite_shell_congr (a : finiteShell P X)
    (eq : ∀ j, ∀ᶠ n in atTop, X n j = Y n j) : finiteShell P Y := by
  obtain ⟨E,hE,f,df⟩ := a
  refine ⟨E,hE,f,fun j => (df j).congr' ?_⟩
  filter_upwards [eq j] with n hn
  rw [hn]

theorem Compose.finite_shell_scale {u : ℕ → ℂ} {c : ℂ}
    (a : finiteShell P X) (limit : Tendsto u atTop (𝓝 c)) :
    finiteShell P (fun n j => u n * X n j) := by
  obtain ⟨E,hE,f,df⟩ := a
  refine ⟨E,hE,fun n => u n • f n,?_⟩
  intro j
  have t := limit.mul (df j)
  rw [mul_zero] at t
  simpa only [mul_sub,Submodule.coe_smul_of_tower,map_smul,smul_eq_mul] using t

#print axioms XuGap.Compose.finite_shell_series
#print axioms XuGap.Compose.finite_shell_congr
#print axioms XuGap.Compose.finite_shell_scale
end XuGap
