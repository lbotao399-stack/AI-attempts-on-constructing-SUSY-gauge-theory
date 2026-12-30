import JtJoint
import JtWeak

/-!
# A regular deformation from ordinary derivatives to the full covariant evaluation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open LatticeDag.Symmetry

def term (Φ : Smooth) (s : ℝ) : Factor → Smooth.Grassmann Φ.size
  | (.curv ds ρ σ, a) => algebraMap ℂ _ ((amp Φ s).covs ds (correction Φ ρ σ s) 0 a)
  | (.gluino ds α, a) => ExteriorAlgebra.ι ℂ fun k => (amp Φ s).covs ds (Φ.ψ k α) 0 a

def path (Φ : Smooth) (s : ℝ) : Raw →ₐ[ℂ] Smooth.Grassmann Φ.size :=
  FreeAlgebra.lift ℂ (term Φ s)

theorem path_zero (Φ : Smooth) : path Φ 0 = linValue Φ := by
  have h (ρ σ : Fin 4) : correction Φ ρ σ 0 = curl Φ ρ σ := by
    funext x; simp only [correction,Complex.ofReal_zero,zero_smul,add_zero]
  apply FreeAlgebra.hom_ext
  funext p
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩ <;>
    simp only [path,linValue,Function.comp_apply,FreeAlgebra.lift_ι_apply,term,leading,zero_jets,
      h]

theorem term_scaled (Φ : Smooth) (s : ℝ) (p : Factor) :
    (amp Φ s).factor p = (s : ℂ) • term Φ s p := by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · have h : ContDiff ℝ ∞ (correction Φ ρ σ s) :=
      (smooth_correction Φ ρ σ).comp (contDiff_const.prodMk contDiff_id)
    simp only [Smooth.factor,term,amp_curvature,covs_smul _ _ h]
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,Algebra.smul_def]
  · change (ExteriorAlgebra.ι ℂ (fun k : Fin Φ.size =>
        (amp Φ s).covs ds (fun x => (s : ℂ) • Φ.ψ k α x) 0 a) : Smooth.Grassmann Φ.size) = _
    simp only [covs_smul _ _ (Φ.ψ_smooth _ _),Pi.smul_apply,term]
    exact map_smul (ExteriorAlgebra.ι ℂ) (s : ℂ) _

theorem path_ne_zero (Φ : Smooth) (s : ℝ) (hs : s ≠ 0) :
    (amp Φ s).value.comp (dilate (s : ℂ)⁻¹) = path Φ s := by
  apply FreeAlgebra.hom_ext
  funext p
  simp only [Function.comp_apply,AlgHom.comp_apply,dilate_factor,map_smul,Smooth.value,
    path,FreeAlgebra.lift_ι_apply,term_scaled,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hs)]

theorem component {v : ℝ → VectorField} (h : Continuous (Function.uncurry v)) (a : Fin 3) :
    Continuous (fun s => v s 0 a) := by
  have hp : Continuous (fun s : ℝ => (s, (0 : R4))) := continuous_id.prodMk continuous_const
  exact (continuous_apply a : Continuous (fun z : Fin 3 → ℂ => z a)).comp (h.comp hp)

theorem term_mem (Φ : Smooth) (p : Factor) :
    (fun s => term Φ s p) ∈ curves (Smooth.Grassmann Φ.size) := by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · have h := (smooth_amp_jets Φ ds _ (smooth_correction Φ ρ σ)).continuous
    have q : Continuous fun s => (amp Φ s).covs ds (correction Φ ρ σ s) 0 a :=
      component h a
    simp only [term,Algebra.algebraMap_eq_smul_one]
    exact curve_smul q.continuousAt _
  · let z := fun (s : ℝ) (k : Fin Φ.size) => (amp Φ s).covs ds (Φ.ψ k α) 0 a
    have ct (k : Fin Φ.size) : Continuous (fun s => z s k) := by
      have h := (smooth_amp_jets Φ ds (fun _ => Φ.ψ k α)
        ((Φ.ψ_smooth k α).comp contDiff_snd)).continuous
      exact component h a
    have e : (fun s => term Φ s (.gluino ds α, a)) =
        ∑ k, fun s => z s k • (ExteriorAlgebra.ι ℂ (Pi.single k 1) : Smooth.Grassmann Φ.size) := by
      funext s
      rw [Finset.sum_apply]
      simp only [term,← map_smul,← map_sum]
      congr 1
      funext k
      simp [Finset.sum_apply,Pi.single_apply,z]
    rw [e]
    exact Submodule.sum_mem _ fun k _ => curve_smul (ct k).continuousAt _

theorem path_mem (Φ : Smooth) (x : Raw) :
    (fun s => path Φ s x) ∈ curves (Smooth.Grassmann Φ.size) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]; exact curve_const _
  | grade1 i => simp only [path,FreeAlgebra.lift_ι_apply]; exact term_mem Φ i
  | mul a b ha hb => simp only [map_mul]; exact curve_mul ha hb
  | add a b ha hb => simp only [map_add]; exact add_mem ha hb

#print axioms LinearJets.term
#print axioms LinearJets.path
#print axioms LinearJets.path_zero
#print axioms LinearJets.term_scaled
#print axioms LinearJets.path_ne_zero
#print axioms LinearJets.component
#print axioms LinearJets.term_mem
#print axioms LinearJets.path_mem
end LinearJets
