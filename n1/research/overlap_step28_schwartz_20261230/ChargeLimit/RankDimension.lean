import ChargeLimit.InvariantVectors
import ChargeLimit.VacuumRank

/-! The numerical rank bound implies a bound on the dimension of
translation-invariant vectors in any cyclic realization. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} (W : SectorBase T) {k : ℕ}

lemma differences_zero {d : Formal} (hd : d ∈ differences) :
    project W (evaluation (kinBase W) d) = 0 := by
  induction hd using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨a,u,rfl⟩ := hd
    rw [map_sub,map_sub,Realization.move]
    exact sub_eq_zero.mpr ((translations W).P_shift a _)
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ ih ik => rw [map_add,map_add,ih,ik,add_zero]
  | smul z _ _ ih => rw [map_smul,map_smul,ih,smul_zero]

lemma vanishes_zero {v : Formal} (hv : Vanishes (vacuumNumber (kinBase W)) v) :
    project W (evaluation (kinBase W) v) = 0 := by
  let E := evaluation (kinBase W)
  by_contra hn
  have he := sq_pos_of_pos (norm_pos_iff.mpr hn)
  obtain ⟨d,hd,hh⟩ := hv _ he
  have ht : square (vacuumNumber (kinBase W)) (v-d) = ‖E (v-d)‖^2 :=
    (congrArg Complex.re (pairing (kinBase W) _ _).symm).trans (inner_self_eq_norm_sq (𝕜:=ℂ) _)
  have hb : ‖project W (E (v-d))‖^2 ≤ ‖E (v-d)‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((translations W).P_bound _) _
  have hz : project W (E d) = 0 := differences_zero W hd.2
  rw [map_sub,map_sub,hz,sub_zero] at hb
  rw [map_sub] at ht
  exact hh.not_ge (hb.trans_eq ht.symm)

theorem dimension (h : RankAtMost (vacuumNumber (kinBase W)) k) :
    FiniteDimensional ℂ (Fixed W) ∧ Module.finrank ℂ (Fixed W) ≤ k := by
  obtain ⟨v,_,hv⟩ := h
  let e (i : Fin k) := project W (evaluation (kinBase W) (v i))
  let A : (Fin k → ℂ) →ₗ[ℂ] Fixed W := ∑ i, (LinearMap.proj i).smulRight (e i)
  have hm : A.range = ⊤ := by
    apply fixed_span W A.range.closed_of_finiteDimensional
    intro w hw
    obtain ⟨a,ha⟩ := hv w hw
    have ht := vanishes_zero W ha
    rw [map_sub,map_sub,sub_eq_zero,evaluation_ket,map_sum,map_sum] at ht
    exact ⟨a,by simpa only [A,LinearMap.sum_apply,LinearMap.smulRight_apply,
      LinearMap.proj_apply,e,map_smul,projectedWord] using ht.symm⟩
  have hs := LinearMap.range_eq_top.mp hm
  haveI := FiniteDimensional.of_surjective A hs
  exact ⟨this,by simpa using LinearMap.finrank_le_finrank_of_surjective hs⟩

end ChargeLimit.Vacua
