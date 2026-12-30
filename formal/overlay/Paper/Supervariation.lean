import Paper.Variation

/-! # The supersymmetry variation on the lattice -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex MeasureTheory Module
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {N : ℕ+}

/-! ## The definitions -/
/-- `(γ_μ λ^a(x))_α`, the variation of the gauge field at the link `μ`. -/
def turnField (x : Lattice N) (α μ : Fin 4) (a : Fin 3) : Grassmann N := ∑ s, gamma μ α s • gluino (x,s,a)
/-- `(β/2) ∑ F^a_{ρσ} (γ_ρ γ_σ C⁻¹)_{αs}`, the variation of `λ^a_s(x)`; here `C⁻¹ = -C`. -/
def gluinoShift (β : ℝ) (x : Lattice N) (α s : Fin 4) (a : Fin 3) (U : GaugeField (N*2)) : ℂ :=
  -(β/2) * ∑ ρ, ∑ σ, fieldStrength U x ρ σ a * (gamma ρ * gamma σ * chargeConj) α s
/-- The supersymmetry variation at the site `x` with spinor index `α`: `δU_μ = i (γ_μ λ^a)_α σ_a U_μ` for the links that start at
`2x+1`, and `δλ = (β/2) F_{ρσ} γ_ρ γ_σ C⁻¹`. -/
def variation (β : ℝ) (x : Lattice N) (α : Fin 4) (O : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ μ, ∑ a, linkSlope (fineSite x,μ) a O U * turnField x α μ a + ∑ s, ∑ a, gluinoShift β x α s a U • deriv (x,s,a) (O U)
/-- The variation of the action, with the opposite sign. -/
def response (cut : Lattice N) (w : Weight N) (β : ℝ) (x : Lattice N) (α : Fin 4) (U : GaugeField (N*2)) : Grassmann N :=
  -(∑ μ, ∑ a, linkForce cut w x μ a U * turnField x α μ a + ∑ s, ∑ a, gluinoShift β x α s a U • slopeForm (pairForm cut U) (x,s,a))

/-! ## The identity -/
section
lemma form_commute {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (y : Grass n) : form M*y=y*form M :=
  (Subalgebra.mem_center_iff.mp (form_even M) y).symm
lemma gaussian_commute {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (y : Grass n) : gaussianOn M*y=y*gaussianOn M := by
  refine (Subalgebra.mem_center_iff.mp (?_ : gaussianOn M ∈ Subalgebra.center ℂ (Grass n)) y).symm
  unfold gaussianOn
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (form_even M) k) _
variable (cut : Lattice N) (w : Weight N) {O : GaugeField (N*2) → Grassmann N}
lemma force_commute (x i a U) (y : Grassmann N) : linkForce cut w x i a U*y=y*linkForce cut w x i a U := by
  unfold linkForce
  rw [add_mul,mul_add,form_commute,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
lemma slope_mul_const (hO : Smooth O) (e a) (y : Grassmann N) (U) : linkSlope e a (fun U => O U*y) U=linkSlope e a O U*y :=
  (hO.map (LinearMap.mulRight ℂ y)).slope_eq ((hO.slope e a U).map (LinearMap.mulRight ℂ y))
lemma integrand_add (A B : GaugeField (N*2) → Grassmann N) (U) : integrand cut w (fun U => A U+B U) U=integrand cut w A U+integrand cut w B U := by
  simp only [integrand,mul_add,map_add]
lemma integrand_sum {ι : Type*} (s : Finset ι) (A : ι → GaugeField (N*2) → Grassmann N) (U) :
    integrand cut w (fun U => ∑ i ∈ s, A i U) U=∑ i ∈ s, integrand cut w (A i) U := by
  simp only [integrand,Finset.mul_sum,map_sum]
/-- Integration by parts for one gluino component. -/
lemma gluino_identity (p : Component N) (c : GaugeField (N*2) → ℂ) (U) :
    integrand cut w (fun U => c U • deriv p (O U)+O U*(c U • slopeForm (pairForm cut U) p)) U=0 := by
  have h := berezin_deriv p (O U*gaussianOn (pairForm cut U))
  rw [passes_gaussian (pairForm cut U) p (O U),deriv_gaussian,← gaussian_commute _ (deriv p (O U)),← mul_assoc,← gaussian_commute,mul_assoc,map_add] at h
  simp only [integrand,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  linear_combination (w.density U*c U : ℂ)*h
/-- **The identity for the supersymmetry variation of an arbitrary observable.** -/
theorem variation_identity (hw : Smooth fun U => (w.density U:ℂ)) (hO : Smooth O) (hc : ∀ s a (x : Lattice N) α β, Smooth (gluinoShift β x α s a)) (β : ℝ) (x : Lattice N) (α : Fin 4) :
    Integrable (integrand cut w (variation β x α O)) (gaugeMeasure (N*2)) ∧
    Integrable (integrand cut w fun U => O U*response cut w β x α U) (gaugeMeasure (N*2)) ∧
    ∫ U, integrand cut w (variation β x α O) U ∂gaugeMeasure (N*2)=
      ∫ U, integrand cut w (fun U => O U*response cut w β x α U) U ∂gaugeMeasure (N*2) := by
  let F : Fin 4 → Fin 3 → GaugeField (N*2) → ℂ := fun μ a => integrand cut w fun U =>
    linkSlope (fineSite x,μ) a (fun U => O U*turnField x α μ a) U+O U*turnField x α μ a*linkForce cut w x μ a U
  have hF : ∀ μ a, Integrable (F μ a) (gaugeMeasure (N*2)) ∧ ∫ U, F μ a U ∂gaugeMeasure (N*2)=0 := fun μ a =>
    link_identity cut w hw (hO.map (LinearMap.mulRight ℂ (turnField x α μ a))) x μ a
  have tv : Tame (variation β x α O) := by
    refine (Tame.sum _ fun μ => Tame.sum _ fun a => (hO.slope_tame (fineSite x,μ) a).map (LinearMap.mulRight ℂ (turnField x α μ a))).add
      (Tame.sum _ fun s => Tame.sum _ fun a => ?_)
    obtain ⟨m,b⟩ := tame_scalar (hc s a x α β).tame
    exact (hO.tame.map (deriv (x,s,a))).smul m b
  have e : ∀ U, integrand cut w (variation β x α O) U-integrand cut w (fun U => O U*response cut w β x α U) U=∑ μ, ∑ a, F μ a U := fun U => by
    have g : ∑ s, ∑ a, integrand cut w (fun U => gluinoShift β x α s a U • deriv (x,s,a) (O U)+
        O U*(gluinoShift β x α s a U • slopeForm (pairForm cut U) (x,s,a))) U=0 :=
      Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => gluino_identity cut w _ _ _
    rw [← add_zero (∑ μ, ∑ a, F μ a U),← g]
    simp only [F,slope_mul_const hO,mul_assoc,← force_commute cut w _ _ _ _ (turnField _ _ _ _)]
    simp only [integrand,variation,response,mul_neg,map_neg,mul_add,map_add,Finset.mul_sum,map_sum,Finset.sum_add_distrib]
    ring
  have iv := integrand_integrable cut w tv
  have is : Integrable (fun U => ∑ μ, ∑ a, F μ a U) (gaugeMeasure (N*2)) := integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun a _ => (hF μ a).1
  have q : (integrand cut w fun U => O U*response cut w β x α U)=fun U => integrand cut w (variation β x α O) U-∑ μ, ∑ a, F μ a U :=
    funext fun U => by rw [← e U]; ring
  have ir : Integrable (integrand cut w fun U => O U*response cut w β x α U) (gaugeMeasure (N*2)) := by rw [q]; exact iv.sub is
  refine ⟨iv,ir,?_⟩
  rw [q,integral_sub iv is,integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun a _ => (hF μ a).1]
  simp only [integral_finsetSum _ fun a _ => (hF _ a).1,(hF _ _).2,Finset.sum_const_zero,sub_zero]
end
end
end Paper
