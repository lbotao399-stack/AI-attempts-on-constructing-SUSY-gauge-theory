import TheorySupport

/-!
# Recover the joint support from the original spectrum test

A compactly supported symbol excludes a neighborhood, not just its
centre. The map to the joint calculus changes the spatial sign.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

open MeasureTheory

theorem spectral_null (b : Base T) {S : Set E4}
    (spec : T.U.SpectrumIn S) {A : Set E4} (a : IsOpen A) (dis : Disjoint A S)
    (v : T.H) : b.K.μ v A = 0 := by
  let K := b.K
  let c : T.U.BorelCalculus := ⟨K.read, K.μ, K.finite, K.support, K.one, K.add, K.smul,
    K.mul, K.star, K.bound, K.measure, K.square, K.trans⟩
  refine measure_null_of_locally_null _ fun p hp => ?_
  obtain ⟨χ, _, sub, one, _⟩ := Band.exists_cutoff (isCompact_singleton (x := p)) a
    (singleton_subset_iff.mpr hp)
  have z : Band.smear T.U (Band.ofSym χ) v = 0 :=
    spec _ (by rw [Band.symbol_ofSym]; exact dis.mono_left sub) v
  rw [CalculusLaws.smear_read c, Band.symbol_ofSym,
    CalculusLaws.read_eq_zero c (CalculusLaws.test_bdd χ), ae_iff] at z
  have on := eventually_nhdsSet_iff_forall.mp one p (mem_singleton p)
  exact ⟨{q | χ q ≠ 0}, mem_nhdsWithin_of_mem_nhds
    (on.mono fun q hq => show χ q ≠ 0 by rw [hq]; exact one_ne_zero), z⟩

theorem support_of_spectrum (b : Base T) {d : ℝ} (spec : T.U.SpectrumIn (gapped d)) :
    ∀ q ∈ XuGap.jointSupport b.J.μ, q = 0 ∨ d^2 ≤ q.1^2 - ‖q.2‖^2 := by
  let A : Set XuGap.FourMomentum := {q | q ≠ 0 ∧ q.1^2 - ‖q.2‖^2 < d^2}
  have a : IsOpen A := by
    have u : IsOpen {q : XuGap.FourMomentum | q ≠ 0} := isOpen_compl_singleton
    have f : Continuous (fun q : XuGap.FourMomentum => q.1^2 - ‖q.2‖^2) := by fun_prop
    exact u.inter (isOpen_lt f continuous_const)
  have cont : Continuous lowMomentum :=
    (continuous_fst.comp XuGap.splitPosition_continuous).prodMk
      (continuous_snd.comp XuGap.splitPosition_continuous).neg
  have dis : Disjoint (lowMomentum ⁻¹' A) (gapped d) := by
    rw [Set.disjoint_left]
    intro p hp hg
    rcases hg with rfl | ⟨_,hm⟩
    · exact hp.1 (by simp [lowMomentum, XuGap.splitPosition]; rfl)
    · have t := hp.2
      rw [(WardProof.Goal.mass_low p).1, (WardProof.Goal.mass_low p).2] at t
      exact not_lt_of_ge hm t
  intro q hq
  classical
  by_contra! bad
  obtain ⟨v, hv⟩ := hq A a bad
  apply hv
  rw [b.measure, Measure.map_apply WardProof.Goal.lowMomentum_meas a.measurableSet]
  exact spectral_null b spec (a.preimage cont) dis v

#print axioms GoT.Physical.spectral_null
#print axioms GoT.Physical.support_of_spectrum
end GoT.Physical
