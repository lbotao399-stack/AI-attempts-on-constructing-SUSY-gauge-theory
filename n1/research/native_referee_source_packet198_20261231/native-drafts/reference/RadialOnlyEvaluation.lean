import FreeOrdinaryTranslationIdeal
import RadialValueActual

/-! The existing exact radial evaluation uses only the radial jet
condition, not Maxwell or Dirac. This version binds the same source
to arbitrary Smooth, which is essential for classicalZero rather
than only freeNull. -/
noncomputable section
open scoped BigOperators
open LatticeGap LinearJets.RadialGaussian LinearJets.RadialRaw LinearJets.RadialWick
namespace LinearJets.RadialOnly

structure Constraint (Φ:Smooth):Prop where
  radial:∀ x a,∑ μ,x μ*Φ.A μ x a=0

def onlyRadialEvaluation:Prop:=∀ Φ:Smooth,Constraint Φ→∀ P:Raw,
  Φ.value P=linValue Φ(expand P)

theorem radial_first_jet (Φ:Smooth) (h:Constraint Φ) (μ:Fin 4) (ds:List (Fin 4)) :
    flat ds (Φ.pot μ) 0+
      ∑ i:Fin ds.length,flat (μ::eraseAt ds i) (Φ.pot (ds.get i)) 0=0 := by
  have h0 : (fun x:R4=>∑ ν,(x ν:ℂ) • Φ.pot ν x)=0 := by
    funext x a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Smooth.pot,Pi.zero_apply]
    exact_mod_cast h.radial x a
  have e := congrFun (congrArg (flat (μ::ds)) h0) 0
  rw [flat_sum] at e
  · simp_rw [flat_coord_smul _ _ (pot_smooth Φ _) _,Pi.zero_apply,Complex.ofReal_zero,zero_smul,zero_add,
      Fin.sum_univ_succ,eraseAt,List.get_cons_zero,List.get_cons_succ,List.take_zero,List.drop_succ_cons,
      List.take_succ_cons,Fin.val_succ,Finset.sum_add_distrib,Finset.sum_comm,δ,
      Finset.sum_ite_eq',Finset.sum_ite_eq] at e
    simpa [flat] using e
  · intro ν
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ ν)).smul (pot_smooth Φ ν)

theorem radial_potential_jet (Φ:Smooth) (h:Constraint Φ) (μ:Fin 4) (ds:List (Fin 4)) :
    ((1:ℂ)/((ds.length:ℂ)+1)) •
      (∑ i:Fin ds.length,flat (eraseAt ds i) (curl Φ (ds.get i) μ) 0) =
    flat ds (Φ.pot μ) 0 := by
  have radial:=radial_first_jet Φ h μ ds
  have e (i:Fin ds.length) :
      flat (eraseAt ds i) (curl Φ (ds.get i) μ) 0 =
        flat ds (Φ.pot μ) 0-flat (μ::eraseAt ds i) (Φ.pot (ds.get i)) 0 := by
    unfold curl
    rw [show (fun x=>partialD (ds.get i) (Φ.pot μ) x-partialD μ (Φ.pot (ds.get i)) x)=
        partialD (ds.get i) (Φ.pot μ)-partialD μ (Φ.pot (ds.get i)) by rfl]
    rw [flat_sub _ ((pot_smooth Φ μ).fderiv_right (by simp) |>.clm_apply contDiff_const)
      ((pot_smooth Φ (ds.get i)).fderiv_right (by simp) |>.clm_apply contDiff_const)]
    rw [←flat_append _ [ds.get i],flat_perm_global (pot_smooth Φ μ) (eraseAt_perm_tail ds i),
      ←flat_append _ [μ],flat_perm_global (pot_smooth Φ _) (List.perm_append_comm _ _)]
  simp_rw [e,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [show (∑ i:Fin ds.length,flat (μ::eraseAt ds i) (Φ.pot (ds.get i)) 0) =
      -flat ds (Φ.pot μ) 0 by
        calc
          _ = -flat ds (Φ.pot μ) 0 + (flat ds (Φ.pot μ) 0 +
             ∑ i:Fin ds.length,flat (μ::eraseAt ds i) (Φ.pot (ds.get i)) 0) := by abel
          _ = _ := by rw [radial,add_zero]]
  rw [sub_neg_eq_add,←Nat.cast_smul_eq_nsmul ℂ,←one_smul ℂ (flat ds (Φ.pot μ) 0),←add_smul,smul_smul]
  have hn : (ds.length:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero ds.length
  rw [div_mul_cancel₀ _ hn,one_smul]

theorem potential_eval_actual (Φ:Smooth) (h:Constraint Φ) (μ:Fin 4) :
    EvenJetsEval Φ (potential μ) (Φ.pot μ) := by
  intro a ds
  unfold potential
  simp_rw [map_smul,map_sum,B_eval Φ _ μ a _]
  -- apply the radial potential vector identity in color a;
  -- exterior scalar embedding preserves the finite sums
  have e:=congrFun (radial_potential_jet Φ h μ ds) a
  simp_rw [Finset.sum_apply,Pi.smul_apply,flat_scalar_read _ _ (curl_smooth Φ _ _)] at e
  simpa [Algebra.smul_def,map_mul,flat_scalar_read ds _ (pot_smooth Φ μ)] using
    congrArg (algebraMap ℂ (Smooth.Grassmann Φ.size)) e

theorem F_eval_actual (Φ:Smooth) (h:Constraint Φ) (ρ σ:Fin 4) :
    EvenJetsEval Φ (F ρ σ) (Φ.curvature ρ σ) := by
  intro a ds
  have e:=cross_even_even_actual Φ (pot_smooth Φ ρ) (pot_smooth Φ σ)
    (potential_eval_actual Φ h ρ) (potential_eval_actual Φ h σ) a ds
  simp [F,map_add,B_eval Φ _ _,e,Smooth.curvature,curl,flatScalar_add,
    flat_scalar_read ds _ (curvature_smooth_global Φ ρ σ)]

theorem D_eval_even_actual (Φ:Smooth) (h:Constraint Φ) (μ:Fin 4)
    {A:ColourJets} {v:VF} (hv:ContDiff ℝ ∞ v) (hA:EvenJetsEval Φ A v) :
    EvenJetsEval Φ (D μ A) (Φ.cov μ v) := by
  intro a ds
  have e:=cross_even_even_actual Φ (pot_smooth Φ μ) hv
    (potential_eval_actual Φ h μ) hA a ds
  simp [D,d,map_add,hA a (ds++[μ]),e,flatScalar_append,flatScalar_add,Smooth.cov,partialD_component μ _ hv]

theorem D_eval_odd_actual (Φ:Smooth) (h:Constraint Φ) (μ:Fin 4)
    {A:ColourJets} {v:Fin Φ.size→VF} (hv:∀ k,ContDiff ℝ ∞ (v k)) (hA:OddJetsEval Φ A v) :
    OddJetsEval Φ (D μ A) (fun k=>Φ.cov μ (v k)) := by
  intro a ds
  have e:=cross_even_odd_actual Φ (pot_smooth Φ μ) hv
    (potential_eval_actual Φ h μ) hA a ds
  simp [D,d,map_add,hA a (ds++[μ]),e,←map_add,flatScalar_append,flatScalar_add,Smooth.cov,partialD_component μ _ (hv _)]

theorem covs_eval_even_actual (Φ:Smooth) (h:Constraint Φ) (ds:Dirs)
    {A:ColourJets} {v:VF} (hv:ContDiff ℝ ∞ v) (hA:EvenJetsEval Φ A v) :
    EvenJetsEval Φ (covs ds A) (Φ.covs ds v) := by
  induction ds with
  | nil=>exact hA
  | cons μ ds ih=>exact D_eval_even_actual Φ h μ (covs_smooth Φ ds hv) ih

theorem covs_eval_odd_actual (Φ:Smooth) (h:Constraint Φ) (ds:Dirs)
    {A:ColourJets} {v:Fin Φ.size→VF} (hv:∀ k,ContDiff ℝ ∞ (v k)) (hA:OddJetsEval Φ A v) :
    OddJetsEval Φ (covs ds A) (fun k=>Φ.covs ds (v k)) := by
  induction ds with
  | nil=>exact hA
  | cons μ ds ih=>exact D_eval_odd_actual Φ h μ (fun k=>covs_smooth Φ ds (hv k)) ih

theorem actualRadialEvaluation : onlyRadialEvaluation := by
  intro Φ hΦ P
  have eq : Φ.value=(linValue Φ).comp expand := by
    apply FreeAlgebra.hom_ext
    funext p
    rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
    · simpa [Smooth.value,Smooth.factor,expand,letter,flatScalar] using
        (covs_eval_even_actual Φ hΦ ds (curvature_smooth_global Φ ρ σ)
          (F_eval_actual Φ hΦ ρ σ) a []).symm
    · simpa [Smooth.value,Smooth.factor,expand,letter,flatScalar] using
        (covs_eval_odd_actual Φ hΦ ds (fun k=>Φ.ψ_smooth k α)
          (X_eval Φ α) a []).symm
  exact DFunLike.congr_fun eq P


#print axioms LinearJets.RadialOnly.actualRadialEvaluation
end LinearJets.RadialOnly
