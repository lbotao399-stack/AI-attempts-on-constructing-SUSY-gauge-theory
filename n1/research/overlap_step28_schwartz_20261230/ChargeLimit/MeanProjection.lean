import ChargeLimit.MeanFields
import ChargeLimit.Disintegration

/-! In any ergodic law the second moments are determined by the
aggregate. Both the test and its adjoint may have Schwartz tails.
Only the translation differences used in the infimum are compact. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered Realization Vacua
variable {S : Type} [MeasurableSpace S] {P : Measure S}
  {M N : S → Word → ℂ} {m : Word → ℂ}

lemma LocalMoments.fixed_difference (h : LocalMoments m) (v : Formal)
    {d : Formal} (hd : d ∈ differences) : fixedSquare m v ≤ square m (v-d) := by
  obtain ⟨T,W,_,he⟩ := h.cyclic
  rw [← he,all_projections W,square_eval W,map_sub]
  have hb := pow_le_pow_left₀ (norm_nonneg _) ((translations W).P_bound
    (evaluation (kinBase W) (v-d))) 2
  rw [← show Vacua.project W = (translations W).P from rfl,map_sub,map_sub,
    differences_zero W hd,sub_zero] at hb
  exact hb

namespace WordMean
variable (h : WordMean P M m)
include h

lemma congr (he : M =ᵐ[P] N) : WordMean P N m := by
  intro w
  have hw : (fun s => M s w) =ᵐ[P] (fun s => N s w) := he.mono fun _ e => congrFun e w
  exact ⟨(h w).integrable.congr hw,(integral_congr_ae hw.symm).trans (h w).mean⟩

lemma second_le (hs : ∀ᵐ s ∂P, InvariantState (M s)) (v : Formal) :
    Integrable (fun s => ‖readSum (M s) v‖^2) P ∧
    (∫ s, ‖readSum (M s) v‖^2 ∂P) ≤ fixedSquare m v := by
  have hx (d : Formal) (hd : d ∈ differences) :
      Integrable (fun s => ‖readSum (M s) v‖^2) P ∧
      (∫ s, ‖readSum (M s) v‖^2 ∂P) ≤ square m (v-d) := by
    have hm := h.form (v-d) (v-d)
    have he : (∫ s, square (M s) (v-d) ∂P) = square m (v-d) :=
      (integral_re hm.integrable).trans (congrArg Complex.re hm.mean)
    have hl : ∀ᵐ s ∂P, ‖readSum (M s) v‖^2 ≤ square (M s) (v-d) :=
      hs.mono fun _ g => g.bound _ hd
    have hu : AEStronglyMeasurable (fun s => ‖readSum (M s) v‖) P := by
      simp_rw [read_gram]
      exact (h.form _ _).integrable.1.norm
    have hi : Integrable (fun s => ‖readSum (M s) v‖^2) P :=
      hm.integrable.re.mono' (by simp only [pow_two]; exact hu.mul hu)
        (hl.mono fun s g => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact g)
    exact ⟨hi,(integral_mono_ae hi hm.integrable.re hl).trans_eq he⟩
  refine ⟨(hx _ (Submodule.zero_mem _)).1,
    le_csInf (show (costs m v).Nonempty from ⟨_,0,Submodule.zero_mem _,rfl⟩) ?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact (hx d hd.2).2

variable [IsProbabilityMeasure P] (hs : ∀ᵐ s ∂P, MomentAxioms (M s))
include hs

theorem fixed (v : Formal) :
    fixedSquare m v = ∫ s, ‖readSum (M s) v‖^2 ∂P := by
  let D (s : S) := Tubes.euclidean (M s)
  have hd : ∀ᵐ s ∂P, BasicData (D s) := hs.mono fun _ g => g.reconstruct.1.toBasicData
  have he : M =ᵐ[P] fun s => (D s).moment := hs.mono fun _ g => g.reconstruct.2.symm
  have hh := h.congr he
  have hu := h.local_mean (hs.mono fun _ g => ⟨g.fields,g.invariant⟩)
  refine le_antisymm ?_ (h.second_le (hs.mono fun _ g => g.core.state) v).2
  have he' : (fun s => ‖readSum (M s) v‖^2) =ᵐ[P]
      fun s => ‖readSum (D s).moment v‖^2 := he.fun_comp (fun b => ‖readSum b v‖^2)
  rw [integral_congr_ae he']
  obtain ⟨hi,ho⟩ := sweep_of_moments (v:=v) hd (hh.form v v).integrable.re
    (fun n j => hh.form _ _)
  apply ge_of_tendsto ho
  refine Eventually.of_forall fun n => ge_of_tendsto (hi n) (Eventually.of_forall fun j => ?_)
  have hb := hu.fixed_difference v (sweep_difference v n j)
  rwa [sub_sub_cancel] at hb

theorem vanishes (v : Formal) :
    Vanishes m v ↔ ∀ᵐ s ∂P, readSum (M s) v = 0 := by
  have hu := h.local_mean (hs.mono fun _ g => ⟨g.fields,g.invariant⟩)
  obtain ⟨T,W,_,hm⟩ := hu.cyclic
  have hg := all_costs W v
  rw [← all_projections W,hm,h.fixed hs] at hg
  constructor
  · intro hv
    have he : (∫ s, ‖readSum (M s) v‖^2 ∂P) ≤ 0 := by
      by_contra! ht
      obtain ⟨d,hd,hq⟩ := hv _ ht
      exact hq.not_ge (hg.1 ⟨_,hd,rfl⟩)
    have hi := (h.second_le (hs.mono fun _ g => g.core.state) v).1
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun s => sq_nonneg ‖readSum (M s) v‖) hi).mp
        (le_antisymm he (integral_nonneg fun _ => sq_nonneg _))
    exact hz.mono fun _ e => norm_eq_zero.mp (sq_eq_zero_iff.mp e)
  intro hz ε hε
  have he : (∫ s, ‖readSum (M s) v‖^2 ∂P) = 0 :=
    integral_eq_zero_of_ae (hz.mono fun _ g => by simp [g])
  obtain ⟨_,⟨d,hd,rfl⟩,ht⟩ := hg.exists_between (he.trans_lt hε)
  exact ⟨_,hd,ht.2⟩

end WordMean
end ChargeLimit.GNS
