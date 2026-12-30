import MassLift.TwoMaps

/-! Regulator-dependent multiplication preserves the field estimates and the symmetries. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {Z : Submodule ℂ Fam} {u : ℕ → ℕ → ℝ}

/-- No dependence on position, color or the field label. -/
def amp (u : ℕ → ℕ → ℝ) : Fam →ₗ[ℂ] Fam where
  toFun F i N := (u i N : ℂ) • F i N
  map_add' _ _ := by funext i N; simp [smul_add]
  map_smul' c _ := by funext i N; simp [smul_comm (u i N : ℂ) c]

theorem amp_apply (F : Fam) (i N : ℕ) (γ : List (Fin 4)) :
    amp u F i N γ = (u i N : ℂ) • F i N γ := rfl

theorem amp_refl (μ : Fin 4) (F : Fam) :
    amp u (frefl μ F) = frefl μ (amp u F) := by
  funext i N
  ext1 γ
  rw [amp_apply,frefl_apply,frefl_apply,amp_apply,LinearMap.map_smulₛₗ]
  simp [smul_comm (u i N : ℂ)]

theorem amp_par (F : Fam) : amp u (fpar F) = fpar (amp u F) := by
  funext i N
  ext1 γ
  rw [amp_apply,fpar_apply,fpar_apply,amp_apply,map_smul]

def BoundedUnit (u : ℕ → ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ i N, ‖(u i N : ℂ)‖ ≤ B

theorem amp_good (h : BoundedUnit u) {F : Fam} {n : ℕ}
    (hf : Good tr n F) : Good tr n (amp u F) := by
  refine ⟨fun i N γ => Submodule.smul_mem _ _ (hf.1 i N γ),fun γ l ε hε => ?_⟩
  obtain ⟨B,hB⟩ := h
  obtain ⟨C,hC⟩ := hf.2 γ l ε hε
  refine ⟨B*C,fun i N => ?_⟩
  rw [amp_apply,coeff_smul,norm_mul,mul_assoc]
  exact mul_le_mul (hB i N) (hC i N) (norm_nonneg _) ((norm_nonneg _).trans (hB i N))

theorem Respects.amp {M : Label →ₗ[ℂ] Fam} (hm : Respects tr M) (h : BoundedUnit u) :
    Respects tr (MassLift.amp u ∘ₗ M) where
  size n V hV := amp_good h (hm.size n V hV)
  refl μ V := by simp only [LinearMap.comp_apply,hm.refl,amp_refl]
  par V := by simp only [LinearMap.comp_apply,hm.par,amp_par]

def Coupled {t : Trajectory} (u : ℕ → ℕ → ℝ)
    (A : Renormalization tr) (B : Renormalization t) : Prop :=
  ∀ V ∈ Label.dim 6, fam A V = amp u (fam B V)

#print axioms MassLift.amp
#print axioms MassLift.amp_apply
#print axioms MassLift.amp_refl
#print axioms MassLift.amp_par
#print axioms MassLift.BoundedUnit
#print axioms MassLift.amp_good
#print axioms MassLift.Respects.amp
#print axioms MassLift.Coupled

end MassLift
end
