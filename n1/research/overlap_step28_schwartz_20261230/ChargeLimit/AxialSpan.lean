import ChargeLimit.AxialRank

/-! Density using all compact odd bilinear words and the unit, with
no a priori bound on their number or approximation coefficients.
The numerical condition uses finite sums and arbitrarily small errors. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.GNS
open Physical

def axialSums : Submodule ℂ Formal :=
  Submodule.span ℂ {u | ∃ w, CompactWord w ∧ (w = [] ∨ OddProduct w) ∧ ket w = u}

def AxialSpan (m : Word → ℂ) : Prop :=
  ∀ w, CompactWord w → ∀ ε : ℝ, 0 < ε →
    ∃ u ∈ axialSums, ∃ d ∈ compactSums ⊓ differences, square m (ket w - u - d) < ε

theorem AxialFrame.dense {m : Word → ℂ} (h : AxialFrame m) : AxialSpan m := by
  obtain ⟨n,v,hv,hb⟩ := h
  intro w hw ε hε
  obtain ⟨a,ha⟩ := hv.span w hw
  refine ⟨∑ i, a i • ket (v i),axialSums.sum_mem
    (fun i _ => axialSums.smul_mem _ ?_),ha ε hε⟩
  exact Submodule.subset_span ⟨_,hv.compact i,hb i,rfl⟩

end ChargeLimit.GNS

namespace ChargeLimit.Vacua
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} (W : SectorBase T)

lemma projected_empty : projectedWord W [] = omega W := (translations W).P_fixed (omega W)

lemma projected_mem {M : Submodule ℂ (Fixed W)} (hu : omega W ∈ M)
    (ho : ∀ w, CompactWord w → OddProduct w → projectedWord W w ∈ M)
    {v : Formal} (hv : v ∈ axialSums) : project W (evaluation (kinBase W) v) ∈ M := by
  induction hv using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨w,hc,he,rfl⟩ := hw
    rw [evaluation_ket]
    change projectedWord W w ∈ M
    rcases he with rfl | hb
    · exact (projected_empty W).symm ▸ hu
    exact ho w hc hb
  | zero => rw [map_zero,map_zero]; exact M.zero_mem
  | add _ _ _ _ ih ik => rw [map_add,map_add]; exact M.add_mem ih ik
  | smul z _ _ ih => rw [map_smul,map_smul]; exact M.smul_mem _ ih

theorem axial_dense (h : AxialSpan (vacuumNumber (kinBase W)))
    {M : Submodule ℂ (Fixed W)} (hc : IsClosed (M : Set (Fixed W))) (hu : omega W ∈ M)
    (ho : ∀ w, CompactWord w → OddProduct w → projectedWord W w ∈ M) : M = ⊤ := by
  apply fixed_span W hc
  intro w hw
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  let E := evaluation (kinBase W)
  obtain ⟨u,he,d,hd,ht⟩ := h w hw _ (sq_pos_of_pos hε)
  refine ⟨_,projected_mem W hu ho he,?_⟩
  let a := ket w - u - d
  have eq : square (vacuumNumber (kinBase W)) a = ‖E a‖^2 :=
    (congrArg Complex.re (pairing (kinBase W) _ _).symm).trans (inner_self_eq_norm_sq (𝕜:=ℂ) _)
  have hb : ‖project W (E a)‖^2 < ε^2 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) ((translations W).P_bound _) _)
      (eq ▸ ht : ‖E a‖^2 < ε^2)
  have hn := lt_of_pow_lt_pow_left₀ 2 hε.le hb
  simp only [a,E,map_sub,evaluation_ket,differences_zero W hd.2,sub_zero] at hn
  rw [dist_eq_norm]
  exact hn

end ChargeLimit.Vacua
