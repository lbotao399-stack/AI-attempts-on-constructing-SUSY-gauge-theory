import LocalBounds.FiniteFit
/-! At a finite collection of probes the truncation spaces,
orders and thresholds may differ. For a linear family of tests,
fits on a basis give a single Wilson word for all combinations. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {n : ℕ} {c : Fin n → ℝ → ℂ} {a b : Fin n → ℂ}
    {X Y : Fin n → V} {P : Separated I V}

theorem Compose.fit_as_row {T : I → ℝ → ℂ} (fit : localFit P T) :
    ∃ (m : ℕ) (d : Fin m → ℝ → ℂ) (x : Fin m → V),
      ∀ j, weakTrace d (fun i => P.eval j (x i)) (T j) := by
  obtain ⟨A,⟨E,hE,e⟩,rem⟩ := fit
  let b := Module.finBasis ℂ E
  let f (t : ℝ) : E := ⟨A t,e t⟩
  refine ⟨Module.finrank ℂ E,fun i t => b.repr (f t) i,fun i => (b i : V),?_⟩
  intro j
  refine (rem j).congr' (Eventually.of_forall fun t => ?_)
  have eq := congrArg ((P.eval j).comp E.subtype) (b.sum_repr (f t))
  simp only [map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply,Submodule.subtype_apply] at eq
  exact congrArg (fun y => T j t - y) eq.symm

theorem Compose.fitted_word {U ι : Type} [Fintype ι] (T : U → I → ℝ → ℂ)
    (F : ι → I → ℝ → ℂ) (r : U → ι → ℂ)
    (sum : ∀ u j t, T u j t = ∑ i, r u i * F i j t) (fit : ∀ i, localFit P (F i)) :
    ∃ M : AngularWord P U, M.test = T := by
  classical
  choose m c X rem using fun i => fit_as_row (fit i)
  let J := Σ i, Fin (m i)
  let e := (Fintype.equivFin J).symm
  let d (i : J) := c i.1 i.2
  let A (u : U) (i : J) := r u i.1 • X i.1 i.2
  refine ⟨⟨Fintype.card J,fun i => d (e i),fun u i => A u (e i),T,?_⟩,rfl⟩
  intro u j
  have h := tendsto_finset_sum Finset.univ (fun i _ =>
    Tendsto.const_smul (rem i j) (r u i))
  simp only [smul_zero,Finset.sum_const_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  have he := Equiv.sum_comp e (fun i => d i t • P.eval j (A u i))
  simp only [sum,he]
  simp only [J,Fintype.sum_sigma,A,d,map_smul,smul_eq_mul,wilson_trace_apply,
    mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  simp only [mul_left_comm]

def Compose.pullWord {U B : Type} (M : AngularWord P B) (f : U → B) :
    AngularWord P U where
  n := M.n
  c := M.c
  field u := M.field (f u)
  test u := M.test (f u)
  rem u := M.rem (f u)

variable {B : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]

def Compose.basisFit (P : Separated I V) (T : I → ℝ → (B →ₗ[ℂ] ℂ)) : Prop :=
  ∀ i, localFit P (fun j t => T j t (Module.finBasis ℂ B i))

theorem Compose.fitted_linear (T : I → ℝ → (B →ₗ[ℂ] ℂ)) (fit : basisFit P T) :
    ∃ M : AngularWord P B, M.test = fun b j t => T j t b := by
  let b := Module.finBasis ℂ B
  refine fitted_word _ (fun i j t => T j t (b i)) (fun u i => b.repr u i) ?_ fit
  intro u j t
  have e := congrArg (T j t) (b.sum_repr u)
  simpa only [map_sum,map_smul,smul_eq_mul] using e.symm

#print axioms XuGap.Compose.fit_as_row
#print axioms XuGap.Compose.fitted_word
#print axioms XuGap.Compose.fitted_linear
end XuGap
