import TheoryWeyl
import PhysicalSector.Odd
import PhysicalSector.Native
import PhysicalSector.Purity
import LatticeGap.Final

/-! At the variational threshold itself, in both spectral calculi.
No chart, joint spectrum, positive mass or trial vector is an input. -/

noncomputable section
open Filter MeasureTheory Set GoT GoT.Ward GoT.Physical GoT.PoincareRep GoT.CalculusLaws
open scoped InnerProductSpace Topology
namespace PhysicalSector

variable {T : Theory}

/-- The closed interval and the half-line give the same operator. -/
theorem interval_cut (M : Model T) (d : ℝ) (v : T.H) :
    M.K.read ({p : E4 | p 0 ∈ Icc 0 d}.indicator 1) v = M.J.cut d v := by
  have k : M.J.cut d = M.K.read ({p : E4 | p 0 ≤ d}.indicator 1) := by
    rw [XuGap.JointSpectrum.cut, M.read _ (XuGap.energySymbol_bounded d)]
    congr 1
  rw [k]
  let c : T.U.BorelCalculus := { M.K with }
  let f : E4 → ℂ := {p : E4 | p 0 ∈ Icc 0 d}.indicator 1
  have hf : BddSymbol f := by
    refine ⟨measurable_one.indicator (measurableSet_Icc.preimage
      (show Measurable (fun p : E4 => p 0) by fun_prop)), 1, fun p => ?_⟩
    by_cases h : 0 ≤ p 0 ∧ p 0 ≤ d <;> simp [f, Set.indicator, h]
  have hμ : ∀ᵐ p ∂c.μ v, p ∈ forwardCone := by rw [ae_iff]; exact M.K.support v
  have b := add_bdd hf (mul_bdd (const_bdd (-1)) (ind_bdd d))
  have z := (read_eq_zero c b v).mpr (by
    filter_upwards [hμ] with p hp
    by_cases hi : p 0 ≤ d <;> simp [f, Set.indicator, mem_Icc, hp.1, hi])
  rw [c.add _ _ hf (mul_bdd (const_bdd (-1)) (ind_bdd d)),
      c.smul _ _ (ind_bdd d), ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at z
  exact z

theorem flat_energy (M : Model T) {d : ℝ} (hd : 0 < d) (f : M.J.cut d = M.J.cut 0) :
    M.J.HP d = 0 := by
  have z : M.J.HP 0 = 0 := norm_le_zero_iff.mp (M.J.HP_bound le_rfl)
  calc
    M.J.HP d = M.J.cut d * M.J.HP d := by rw [M.J.cut_HP, min_self]
    _ = 0 := by rw [f, M.J.cut_HP, min_eq_left hd.le, z]

/-- The spectral conclusion of XuGap.MultipletChart.gap_from_continuum,
at a specified mass. This does not identify the inputs of that theorem. -/
def Joint (M : Model T) (d : ℝ) : Prop :=
  0 < d ∧ M.Z.fields.susy.P 0 M.Z.fields.vacuum = 0 ∧
    (∀ i, M.Z.fields.susy.Q i M.Z.fields.vacuum = 0 ∧
      M.Z.fields.susy.bar i M.Z.fields.vacuum = 0) ∧
    M.J.HP d = 0 ∧
    (∀ v : T.H, M.J.cut d v =
      ⟪(M.Z.fields.vacuum : T.H),v⟫_ℂ • (M.Z.fields.vacuum : T.H)) ∧
    LinearMap.range (M.J.cut d).toLinearMap =
      Submodule.span ℂ ({(M.Z.fields.vacuum : T.H)} : Set T.H) ∧
    ∀ p ∈ XuGap.jointSupport M.J.μ, p = 0 ∨ (0 ≤ p.1 ∧ d^2 ≤ p.1^2 - ‖p.2‖^2)

/-- The H1 measurement proof on the actual coefficients, and comparison
of its mass with the optimal physical energy threshold. -/
theorem from_measurements (h : SYM T) {M : Model T} {ξ w : ℂ} (a : Matched M ξ w) :
    XuGap.PhysicalCircles M.C (M.C.mean M.s) ∧
    Measurements M.Z (XuGap.NativeSchwartz.stressLabel M.C (2 * M.c)) ∧
    ∃ e, Joint M e ∧ T.U.SpectrumIn (gapped e) ∧ e ≤ threshold T := by
  obtain ⟨gi, gl, gs⟩ := WardProof.GroupFacts
  obtain ⟨c, m⟩ := native h a
  obtain ⟨e, he, z, q, hp, cut, rg, supp⟩ := measured_gap m
  have sp := spectrum_of_word M he ((M.Z.word_iff_mass he).mpr fun p h' =>
    (supp p h').imp_right And.right)
  exact ⟨c, m, e, ⟨he, z, q, hp, cut, rg, supp⟩, sp,
    (threshold_eq h M).symm ▸ (best_spectrum h M).2 ⟨he, sp⟩⟩

theorem joint (h : SYM T) (M : Model T) : Joint M (threshold T) := by
  rw [threshold_eq h M]
  obtain ⟨best, f, _⟩ := probe h M
  have hd := edge_pos h M
  have z := flat_energy M hd f
  refine ⟨hd, M.Z.ground_energy, M.Z.vacuum_susy, z, ?_, ?_, ?_⟩
  · intro v
    rw [edge, f]
    exact M.J.vacuum_projection _ M.Z.fields.normalized M.Z.ground M.Z.unique v
  · exact XuGap.vacuum_range _ _ _ (M.J.cut_ground M.Z.ground hd.le)
      (M.J.only_vacuum _ M.Z.fields.normalized M.Z.ground M.Z.unique _ hd) z
  · intro p hp
    exact (best.1.2 p hp).imp_right fun m =>
      ⟨(norm_nonneg _).trans (M.J.support_future p hp), m⟩

structure Gap (T : Theory) (M : Model T) : Prop where
  measured : ∃ e, Joint M e ∧ T.U.SpectrumIn (gapped e) ∧ e ≤ threshold T
  joint : Joint M (threshold T)
  ground : T.U.P 0 T.Ω = 0
  projection : ∀ v : T.H, M.K.read ({p : E4 | p 0 ∈ Icc 0 (threshold T)}.indicator 1) v =
    ⟪(T.Ω : T.H),v⟫_ℂ • (T.Ω : T.H)
  support : ∀ v, M.K.μ v (gapped (threshold T))ᶜ = 0
  optimal : IsGreatest {d : ℝ | 0 < d ∧ T.U.SpectrumIn (gapped d)} (threshold T)
  floor : IsGreatest {d : ℝ | EnergyFloor T d} (threshold T)
  variational : IsGLB (energies T) (threshold T)
  odd : ∃ v ∈ T.localVectors, v ≠ 0 ∧ GoT.lo T (-1) v = -v ∧
    ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 ∧
    threshold T * ‖(v : T.H)‖^2 < (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re
  sequence : ∃ v : ℕ → T.U.smooth, Orthonormal ℂ (fun n => (v n : T.H)) ∧
    (∀ n, ⟪(T.Ω : T.H), (v n : T.H)⟫_ℂ = 0) ∧
    Tendsto (fun n => ‖(T.U.P 0 (v n) : T.H) - (threshold T : ℂ) • (v n : T.H)‖)
      atTop (𝓝 0)

theorem gap (h : SYM T) (M : Model T) {ξ w : ℂ} (a : Matched M ξ w) : Gap T M := by
  have j := joint h M
  obtain ⟨_, variational, _, floor, optimal, _⟩ := calibrated h
  refine ⟨(from_measurements h a).2.2, j, ?_, ?_, ?_, optimal, floor, variational, ?_, weyl h⟩
  · apply Subtype.ext
    change _ • fderiv ℝ (fun x => T.U.trans x (T.Ω : T.H)) 0 _ = 0
    simp [h.vacuum_trans]
  · intro v
    rw [interval_cut, j.2.2.2.2.1, M.vacuum]
  · exact WardProof.Goal.gapped_null M.toBase fun p hp =>
      (j.2.2.2.2.2.2 p hp).imp_right And.right
  · obtain ⟨v, hv, hn, odd, orth⟩ := odd_local h
    refine ⟨v, hv, hn, odd, orth, ?_⟩
    rw [threshold_eq h M]
    exact strict_floor h M v orth (fun e => hn (Subtype.ext e))

#print axioms PhysicalSector.interval_cut
#print axioms PhysicalSector.flat_energy
#print axioms PhysicalSector.Joint
#print axioms PhysicalSector.from_measurements
#print axioms PhysicalSector.joint
#print axioms PhysicalSector.Gap
#print axioms PhysicalSector.gap
end PhysicalSector
