import MassLift.ScaleMap

/-! Two covariant means preserve any joint condition stable under the reflection and parity averages. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {Z : Submodule ℂ Fam} {u : ℕ → ℕ → ℝ}

/-- Once one component is invariant, continuing to average the pair
cannot change that component. -/
theorem stationary_mean {σ : ℂ →+* ℂ} [RingHomInvPair σ σ]
    {t : Label →ₛₗ[σ] Label} {f : Fam →ₛₗ[σ] Fam}
    {M : Label →ₗ[ℂ] Fam} (h : ∀ V, M (t V) = f (M V)) (hf : ∀ F, f (f F) = F) :
    OneMap.mean t f M = M := by
  ext1 V
  rw [mean_apply,h,hf,← two_smul ℂ,smul_smul]
  norm_num

theorem double_mean (Q : (Label →ₗ[ℂ] Fam) → (Label →ₗ[ℂ] Fam) → Prop)
    (p : ∀ M N, Q M N → Q (OneMap.mean lpar fpar M) (OneMap.mean lpar fpar N))
    (r : ∀ μ M N, Q M N → Q (OneMap.mean (lrefl μ) (frefl μ) M) (OneMap.mean (lrefl μ) (frefl μ) N))
    {M N : Label →ₗ[ℂ] Fam} (h : Q M N) :
    ∃ A B, Q A B ∧ (∀ μ V, A (lrefl μ V) = frefl μ (A V)) ∧
      (∀ V, A (lpar V) = fpar (A V)) ∧ (∀ μ V, B (lrefl μ V) = frefl μ (B V)) ∧
      ∀ V, B (lpar V) = fpar (B V) := by
  obtain ⟨A,⟨T,hT⟩,ar,ap⟩ := exists_mean labelOps famOps (fun A => ∃ B, Q A B)
    (fun A ⟨B,e⟩ => ⟨_,p A B e⟩) (fun μ A ⟨B,e⟩ => ⟨_,r μ A B e⟩) M ⟨N,h⟩
  have pe : OneMap.mean lpar fpar A = A := stationary_mean ap famOps.pp
  have re (μ : Fin 4) : OneMap.mean (lrefl μ) (frefl μ) A = A :=
    stationary_mean (ar μ) (famOps.rr μ)
  obtain ⟨B,e,br,bp⟩ := exists_mean labelOps famOps (Q A)
    (fun B hB => by simpa only [pe] using p A B hB)
    (fun μ B hB => by simpa only [re] using r μ A B hB) T hT
  exact ⟨A,B,e,ar,ap,br,bp⟩

structure BaseMap (R : ℕ → Renormalization tr) (Z : Submodule ℂ Fam)
    (M : Label →ₗ[ℂ] Fam) : Prop where
  good : IsRen tr M
  base : ∀ V ∈ Label.dim 6, M V - fam (R 6) V ∈ Z

variable {R : ℕ → Renormalization tr} {M : Label →ₗ[ℂ] Fam}

theorem initial_map (R : ℕ → Renormalization tr) (Z : Submodule ℂ Fam) :
    BaseMap R Z (fam (R 6)) :=
  ⟨isRen_fam _,fun V _ => by rw [sub_self]; exact zero_mem _⟩

theorem BaseMap.par (a : BaseMap R Z M) (r : Coherence R Z) :
    BaseMap R Z (OneMap.mean lpar fpar M) := by
  refine ⟨fun n V hV => ((a.good n V hV).add (a.good n _ (lpar_dim hV)).par).smul _,
    fun V hV => mean_mem (a.base V hV) ?_⟩
  have e := r.p _ (add_mem (a.base _ (lpar_dim hV)) (r.par 6 le_rfl V hV))
  rwa [sub_add_sub_cancel,map_sub,show fpar (fpar (fam (R 6) V)) = fam (R 6) V
    from famOps.pp _] at e

theorem BaseMap.refl (a : BaseMap R Z M) (r : Coherence R Z) (μ : Fin 4) :
    BaseMap R Z (OneMap.mean (lrefl μ) (frefl μ) M) := by
  refine ⟨fun n V hV => ((a.good n V hV).add ((a.good n _ (lrefl_dim μ hV)).refl μ)).smul _,
    fun V hV => mean_mem (a.base V hV) ?_⟩
  have e := r.r μ _ (add_mem (a.base _ (lrefl_dim μ hV)) (r.refl 6 le_rfl μ V hV))
  rwa [sub_add_sub_cancel,map_sub,show frefl μ (frefl μ (fam (R 6) V)) = fam (R 6) V
    from famOps.rr μ _] at e

#print axioms MassLift.stationary_mean
#print axioms MassLift.double_mean
#print axioms MassLift.BaseMap
#print axioms MassLift.initial_map
#print axioms MassLift.BaseMap.par
#print axioms MassLift.BaseMap.refl

end MassLift
end
