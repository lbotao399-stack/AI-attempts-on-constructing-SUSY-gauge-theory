import JtScale

/-!
# Smooth dependence of every covariant jet on the amplitude
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open LatticeDag.Symmetry

def correction (Φ : Smooth) (ρ σ : Fin 4) (s : ℝ) : VectorField :=
  fun x => curl Φ ρ σ x + (s : ℂ) • cross (Φ.pot ρ x) (Φ.pot σ x)

theorem smooth_curl (Φ : Smooth) (ρ σ : Fin 4) : ContDiff ℝ ∞ (curl Φ ρ σ) :=
  (((pot_smooth Φ σ).fderiv_right (by simp)).clm_apply contDiff_const).sub
    (((pot_smooth Φ ρ).fderiv_right (by simp)).clm_apply contDiff_const)

theorem smooth_correction (Φ : Smooth) (ρ σ : Fin 4) :
    ContDiff ℝ ∞ (Function.uncurry (correction Φ ρ σ)) :=
  ((smooth_curl Φ ρ σ).comp contDiff_snd).add
    (contDiff_fst.smul
      ((cross_smooth (pot_smooth Φ ρ) (pot_smooth Φ σ)).comp contDiff_snd))

theorem amp_curvature (Φ : Smooth) (ρ σ : Fin 4) (s : ℝ) :
    (amp Φ s).curvature ρ σ = fun x => (s : ℂ) • correction Φ ρ σ s x := by
  funext x
  simp only [Smooth.curvature,amp_pot,partialD_smul _ (pot_smooth Φ _),cross_smul_left,
    cross_smul_right,correction,curl,smul_add,smul_sub]

theorem smooth_cross {v w : ℝ × R4 → Fin 3 → ℂ} (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ fun x => cross (v x) (w x) := by
  rw [contDiff_pi] at hv hw ⊢
  intro a
  fin_cases a <;> simp only [cross,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,Matrix.cons_val_succ] <;>
    exact ((hv _).mul (hw _)).sub ((hv _).mul (hw _))

theorem smooth_amp_jets (Φ : Smooth) (ds : List (Fin 4)) (v : ℝ → VectorField)
    (h : ContDiff ℝ ∞ (Function.uncurry v)) :
    ContDiff ℝ ∞ (Function.uncurry fun s => (amp Φ s).covs ds (v s)) := by
  induction ds with
  | nil => exact h
  | cons μ ds ih =>
    let w := fun s => (amp Φ s).covs ds (v s)
    have a : ContDiff ℝ ∞ (fun p : ℝ × R4 => partialD μ (w p.1) p.2) :=
      ContDiff.fderiv_apply (f := fun p : ℝ × R4 => w p.1)
        (ih.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd contDiff_const (by simp)
    have b : ContDiff ℝ ∞ (fun p : ℝ × R4 => (amp Φ p.1).pot μ p.2) := by
      simp only [amp_pot]
      exact contDiff_fst.smul ((pot_smooth Φ μ).comp contDiff_snd)
    exact a.add (smooth_cross b ih)

theorem zero_jets (Φ : Smooth) (ds : List (Fin 4)) (v : VectorField) :
    (amp Φ 0).covs ds v = flat ds v := by
  induction ds with
  | nil => rfl
  | cons μ ds ih =>
    change (amp Φ 0).cov μ ((amp Φ 0).covs ds v) = partialD μ (flat ds v)
    rw [ih]
    funext x
    simp only [Smooth.cov,amp_pot,cross_smul_left]
    simp only [Complex.ofReal_zero,zero_smul,add_zero]

#print axioms LinearJets.correction
#print axioms LinearJets.smooth_curl
#print axioms LinearJets.smooth_correction
#print axioms LinearJets.amp_curvature
#print axioms LinearJets.smooth_cross
#print axioms LinearJets.smooth_amp_jets
#print axioms LinearJets.zero_jets
end LinearJets
