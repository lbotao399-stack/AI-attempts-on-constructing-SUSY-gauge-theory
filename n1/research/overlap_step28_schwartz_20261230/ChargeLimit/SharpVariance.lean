import ChargeLimit.LocalMoments
import ChargeLimit.VacuumBounds

/-! Equality in the second-moment bound forces the absence of a
remaining invariant component orthogonal to the vacuum. The infimum
defining the scalar projection need not be measurably selectable. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.GNS
open Physical Ordered
variable {m : Word → ℂ}

lemma InvariantState.le_fixed (h : InvariantState m) (v : Formal) :
    ‖readSum m v‖^2 ≤ fixedSquare m v := by
  apply le_csInf (show (costs m v).Nonempty from ⟨_,0,Submodule.zero_mem _,rfl⟩)
  rintro _ ⟨d,hd,rfl⟩
  exact h.bound _ hd.2

lemma InvariantState.fixed_le (h : InvariantState m) (v : Formal)
    {d : Formal} (hd : d ∈ compactSums ⊓ differences) : fixedSquare m v ≤ square m (v-d) := by
  have hb : BddBelow (costs m v) := by
    refine ⟨0,?_⟩
    rintro _ ⟨e,_,rfl⟩
    exact h.positive.nonnegative _
  exact csInf_le hb ⟨_,hd,rfl⟩

variable {S : Type*} [MeasurableSpace S] {P : Measure S} {M : S → Word → ℂ}

theorem WordMean.sharp (h : WordMean P M m) (hs : ∀ᵐ s ∂P, LocalMoments (M s))
    (hb : LocalMoments m) (w : Word)
    (hi : Integrable (fun s => ‖M s w‖^2) P)
    (he : (∫ s, ‖M s w‖^2 ∂P) = fixedSquare m (ket w)) :
    ∀ᵐ s ∂P, fixedSquare (M s) (ket w) = ‖M s w‖^2 := by
  let r (s : S) := fixedSquare (M s) (ket w) - ‖M s w‖^2
  have hn : ∀ᵐ s ∂P, 0 ≤ r s := by
    filter_upwards [hs] with s h'
    simpa only [r,sub_nonneg,read_ket] using h'.state.le_fixed (ket w)
  let x (s : S) : ℂ := Real.sqrt (r s)
  have hx : ∀ᵐ s ∂P, ‖x s‖^2 = r s := by
    filter_upwards [hn] with s h'
    simp only [x,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt h']
  have hl (ε : ℝ) (hε : 0 < ε) : SmallMean P x ε := by
    obtain ⟨T,W,_,hm⟩ := hb.cyclic
    have hg := Vacua.all_costs W (ket w)
    rw [← Vacua.all_projections W,hm] at hg
    obtain ⟨_,⟨d,hd,rfl⟩,hq⟩ := hg.exists_between (lt_add_of_pos_right _ hε)
    let v := ket w - d
    have hv := h.form v v
    have hj : Integrable (fun s => square (M s) v) P := hv.integrable.re
    refine ⟨fun s => square (M s) v - ‖M s w‖^2,hj.sub hi,?_,?_⟩
    · have ht : (∫ s, square (M s) v ∂P) = square m v :=
        (integral_re hv.integrable).trans (congrArg Complex.re hv.mean)
      rw [integral_sub hj hi,he,ht,sub_le_iff_le_add,add_comm]
      exact hq.2.le
    filter_upwards [hs,hx] with s ht he'
    rw [he']
    exact sub_le_sub (ht.state.fixed_le (ket w) hd) le_rfl
  obtain ⟨φ,_,ha⟩ := small_subseq (x:=fun _ => x) (fun ε hε =>
    Eventually.of_forall fun _ => hl ε hε)
  filter_upwards [ha,hx] with s hu hh
  have hz : ‖x s‖^2 = 0 := tendsto_nhds_unique tendsto_const_nhds hu.tendsto_atTop_zero
  exact sub_eq_zero.mp (hh.symm.trans hz)

end ChargeLimit.GNS
