import DerivativeFields.Vertical

/-! # Reflection and parity -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open XuGap.ActualFiniteSU2OverlapU01
variable {F : Fam} {i N : ℕ} {γ : List (Fin 4)}
variable {A : Submodule ℂ Fam} {B : ℕ → Submodule ℂ Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}

/-! Parity and all four axis reflections on derivative profiles. -/

/-- The lattice reflection at axis a reverses continuum direction μ precisely
when the last appended lattice index is a. -/
def eps (μ a : Fin 4) := sign a [μ - 1]

theorem eps_self (μ : Fin 4) : eps μ (μ - 1) = -1 := by simp [eps, sign]
theorem eps_other (μ a : Fin 4) (h : a ≠ μ - 1) : eps μ a = 1 := by
  simp [eps, sign, h, Ne.symm h]

theorem sign_snoc (μ a : Fin 4) (γ : List (Fin 4)) :
    sign a (snoc μ γ) = eps μ a * sign a γ := by
  rw [mul_comm]
  simp only [sign, eps, snoc, Function.Embedding.coeFn_mk, List.count_append, pow_add]

theorem shift_par (μ : Fin 4) (F : Fam) : fpar (shift μ F) = shift μ (fpar F) := by
  funext i N
  ext1 γ
  rw [fpar_apply]
  by_cases e : γ ∈ Set.range (snoc μ)
  · obtain ⟨l, rfl⟩ := e
    rw [shift_snoc, shift_snoc, fpar_apply]
  rw [shift_miss _ _ _ e, shift_miss _ _ _ e, map_zero]

theorem shift_refl (μ a : Fin 4) (F : Fam) :
    frefl a (shift μ F) = eps μ a • shift μ (frefl a F) := by
  funext i N
  ext1 γ
  simp only [Pi.smul_apply, Finsupp.smul_apply, frefl_apply]
  by_cases e : γ ∈ Set.range (snoc μ)
  · obtain ⟨l, rfl⟩ := e
    rw [shift_snoc, shift_snoc, frefl_apply, sign_snoc, smul_smul]
  rw [shift_miss _ _ _ e, shift_miss _ _ _ e, map_zero, smul_zero, smul_zero]

theorem vertical_par (μ : Fin 4) (F : Fam) : fpar (vertical μ F) = vertical μ (fpar F) := by
  simp only [vertical, LinearMap.smul_apply, map_smul, shift_par]

theorem vertical_refl (μ a : Fin 4) (F : Fam) :
    frefl a (vertical μ F) = eps μ a • vertical μ (frefl a F) := by
  simp only [vertical, LinearMap.smul_apply, LinearMap.map_smulₛₗ, map_neg, map_one,
    shift_refl, smul_comm (eps μ a)]

/-! The signed representation on a derivative output. -/

theorem eps_sq (μ a : Fin 4) : eps μ a * eps μ a = 1 := OneMap.sign_sq a _
theorem eps_real (μ a : Fin 4) : (starRingEnd ℂ) (eps μ a) = eps μ a := star_sign a _

def twist (μ : Fin 4) : OneMap.Ops Label where
  r a := eps μ a • lrefl a
  p := lpar
  rr a V := by
    simp only [LinearMap.smul_apply, LinearMap.map_smulₛₗ, eps_real, lrefl_lrefl, smul_smul,
      eps_sq, one_smul]
  pp := lpar_lpar
  rp a V := by simp only [LinearMap.smul_apply, lrefl_lpar, map_smul]
  comm a b hab V := by
    simp only [LinearMap.smul_apply, LinearMap.map_smulₛₗ, eps_real, lrefl_comm hab,
      RingHom.id_apply]
    exact smul_comm _ _ _

def Axial (μ : Fin 4) (D : Module.End ℂ Label) : Prop :=
  (∀ a V, D (lrefl a V) = eps μ a • lrefl a (D V)) ∧
  ∀ V, D (lpar V) = lpar (D V)

/-! Preserving the insertion identity under parity and signed reflection averaging. -/

theorem Tied.parity (h : Tied R A μ D) (e : Covariant R)
    (p : ∀ F ∈ OneMap.null tr A, fpar F ∈ OneMap.null tr A) :
    Tied R A μ (mean lpar lpar D) := by
  intro V
  rw [mean_apply, map_smul, map_add]
  apply mean_mem (h V)
  have hl := p _ (h (lpar V))
  rw [map_sub, vertical_par, ← e.par, ← e.par, lpar_lpar] at hl
  exact hl

theorem Tied.axis (h : Tied R A μ D) (e : Covariant R) (a : Fin 4)
    (p : ∀ F ∈ OneMap.null tr A, frefl a F ∈ OneMap.null tr A) :
    Tied R A μ (mean (lrefl a) (eps μ a • lrefl a) D) := by
  intro V
  rw [mean_apply, map_smul, map_add]
  apply mean_mem (h V)
  have hl := (OneMap.null tr A).smul_mem (eps μ a) (p _ (h (lrefl a V)))
  rw [map_sub, vertical_refl, ← e.refl, ← e.refl, lrefl_lrefl, smul_sub, smul_smul,
    eps_sq, one_smul] at hl
  rw [LinearMap.smul_apply, map_smul]
  exact hl

theorem average (hd : Raises D) (h : Tied R A μ D) (e : Covariant R)
    (p : ∀ F ∈ OneMap.null tr A, fpar F ∈ OneMap.null tr A)
    (r : ∀ a, ∀ F ∈ OneMap.null tr A, frefl a F ∈ OneMap.null tr A) :
    ∃ D, (Raises D ∧ Tied R A μ D) ∧ Axial μ D := by
  apply exists_mean labelOps (twist μ) (fun M => Raises M ∧ Tied R A μ M) _ _ D ⟨hd,h⟩
  · rintro M ⟨l, t⟩
    refine ⟨fun n V hV => ?_, t.parity e p⟩
    rw [mean_apply]
    exact Submodule.smul_mem _ _ (add_mem (l n _ hV) (lpar_dim (l n _ (lpar_dim hV))))
  rintro a M ⟨l, t⟩
  refine ⟨fun n V hV => ?_, t.axis e a (r a)⟩
  rw [mean_apply]
  exact Submodule.smul_mem _ _ (add_mem (l n _ hV)
    (Submodule.smul_mem _ (eps μ a) (lrefl_dim a (l n _ (lrefl_dim a hV)))))

#print axioms DerivativeFields.eps
#print axioms DerivativeFields.eps_self
#print axioms DerivativeFields.eps_other
#print axioms DerivativeFields.sign_snoc
#print axioms DerivativeFields.shift_par
#print axioms DerivativeFields.shift_refl
#print axioms DerivativeFields.vertical_par
#print axioms DerivativeFields.vertical_refl
#print axioms DerivativeFields.eps_sq
#print axioms DerivativeFields.eps_real
#print axioms DerivativeFields.twist
#print axioms DerivativeFields.Axial
#print axioms DerivativeFields.Tied.parity
#print axioms DerivativeFields.Tied.axis
#print axioms DerivativeFields.average

end DerivativeFields
end
