import ChargeLimit.NumericModel
import ChargeLimit.CompactVectors

/-! Ergodicity can be tested with compact words. The approximants
are differences before taking any quotient, so a vacuum in every
other invariant representation annihilates the very same sums. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.GNS
open Physical Physical.CoreDomain Ordered

def compactSums : Submodule ℂ Formal :=
  Submodule.span ℂ {v | ∃ w, CompactWord w ∧ v = ket w}

lemma compact_ket {w : Word} (h : CompactWord w) : ket w ∈ compactSums :=
  Submodule.subset_span ⟨w,h,rfl⟩

lemma compact_prepend (l : Paper.Field) {f : Test} (hf : HasCompactSupport (⇑f))
    {u : Formal} (hu : u ∈ compactSums) : prepend l f u ∈ compactSums := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,hw,rfl⟩ := h
    rw [prepend_ket]
    apply compact_ket
    intro e he
    rcases List.mem_cons.mp he with rfl|h
    · exact hf
    · exact hw _ h
  | zero => rw [map_zero]; exact compactSums.zero_mem
  | add _ _ _ _ ih ik => rw [map_add]; exact compactSums.add_mem ih ik
  | smul z _ _ ih => rw [map_smul]; exact compactSums.smul_mem z ih

lemma compact_motion (a : X) (A : Spin) {u : Formal} (hu : u ∈ compactSums) :
    motion a A u ∈ compactSums := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,hw,rfl⟩ := h
    rw [motion_ket]
    induction w with
    | nil => exact compact_ket hw
    | cons e w ih =>
      rcases e with ⟨l,f⟩
      rw [basisMotion]
      exact compactSums.sum_mem (fun j _ => compactSums.smul_mem _ (compact_prepend j
        (CompactVectors.push_compact a A (compact_head hw)) (ih (compact_tail hw))))
  | zero => rw [map_zero]; exact compactSums.zero_mem
  | add _ _ _ _ ih ik => rw [map_add]; exact compactSums.add_mem ih ik
  | smul z _ _ ih => rw [map_smul]; exact compactSums.smul_mem z ih

variable {D : Data}

lemma approximate_sum {T : QuantumTheory} (W : SectorBase T) (u : Formal) :
    ∃ v : ℕ → Formal, (∀ n, v n ∈ compactSums) ∧
      Tendsto (fun n => Realization.evaluation (kinBase W) (v n)) atTop
        (𝓝 (Realization.evaluation (kinBase W) u)) := by
  induction u using atom_induction with
  | hz => exact ⟨fun _ => 0,fun _ => compactSums.zero_mem,tendsto_const_nhds⟩
  | ha _ _ ih ik =>
    obtain ⟨u,hu,ht⟩ := ih
    obtain ⟨v,hv,hs⟩ := ik
    refine ⟨fun n => u n + v n,fun n => compactSums.add_mem (hu n) (hv n),?_⟩
    simp only [map_add]
    exact ht.add hs
  | hs z w =>
    refine ⟨fun n => z • ket (truncate n w),fun n => compactSums.smul_mem _ (compact_ket
      (truncated_compact n w)),?_⟩
    simp only [map_smul,Realization.evaluation_ket]
    exact (vec_cuts W w).const_smul _

lemma approximate_difference {T : QuantumTheory} (W : SectorBase T) {d : Formal} (h : d ∈ differences) :
    ∃ v : ℕ → Formal, (∀ n, v n ∈ compactSums ⊓ differences) ∧
      Tendsto (fun n => Realization.evaluation (kinBase W) (v n)) atTop
        (𝓝 (Realization.evaluation (kinBase W) d)) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,u,rfl⟩ := h
    obtain ⟨v,hv,ht⟩ := approximate_sum W u
    refine ⟨fun n => motion a 1 (v n) - v n,fun n => ⟨compactSums.sub_mem
      (compact_motion _ _ (hv n)) (hv n), Submodule.subset_span ⟨a,v n,rfl⟩⟩,?_⟩
    simp only [map_sub,Realization.move]
    exact (((T.poincare a 1).continuous.tendsto _).comp ht).sub ht
  | zero => exact ⟨fun _ => 0,fun _ => Submodule.zero_mem _,tendsto_const_nhds⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨u,hu,ht⟩ := ih
    obtain ⟨v,hv,hs⟩ := ik
    refine ⟨fun n => u n + v n,fun n => Submodule.add_mem _ (hu n) (hv n),?_⟩
    simp only [map_add]
    exact ht.add hs
  | smul z _ _ ih =>
    obtain ⟨v,hv,ht⟩ := ih
    refine ⟨fun n => z • v n,fun n => Submodule.smul_mem _ z (hv n),?_⟩
    simp only [map_smul]
    exact ht.const_smul _

theorem compact_ergodic (b : BasicData D) (v : Formal) (ε : ℝ) (hε : 0 < ε) :
    ∃ d ∈ compactSums ⊓ differences, (gram (entry D.moment)
      (center (entry D.moment) v - d) (center (entry D.moment) v - d)).re < ε^2 := by
  let K := entry D.moment
  let V := kinBase b.baseModel
  obtain ⟨d,hd,hg⟩ := b.numbers.ergodic v ε hε
  obtain ⟨u,hu,ht⟩ := approximate_difference b.baseModel hd
  have hc := (tendsto_const_nhds (x:=Realization.evaluation V (center K v))).sub ht
  have he := (Complex.continuous_re.tendsto _).comp (hc.inner (𝕜:=ℂ) hc)
  simp only [Function.comp_def,← map_sub,Realization.pairing,b.number] at he
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hg)).exists
  exact ⟨u n,hu n,hn⟩

end ChargeLimit.GNS
