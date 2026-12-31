import GoT.Lib.Band
import PeriodicTests.Readings

/-! Three nonnegative real tests suffice in a slightly enlarged open support. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open scoped ContDiff
open Set

def PositiveTest (f : Test) : Prop := ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0

theorem real_part (L : ℂ →L[ℝ] ℝ) (f : Test) (hf : HasCompactSupport f) :
    ∃ g : Test, tsupport g ⊆ tsupport f ∧ ∀ x, g x = (L (f x) : ℂ) := by
  have s : tsupport (fun x => (L (f x) : ℂ)) ⊆ tsupport f :=
    closure_mono (support_comp_subset (g := fun z => (L z : ℂ)) (by simp) f)
  have c : HasCompactSupport fun x => (L (f x) : ℂ) :=
    hf.isCompact.of_isClosed_subset (isClosed_tsupport _) s
  have d : ContDiff ℝ ∞ fun x => (L (f x) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (L.contDiff.comp (f.smooth ⊤))
  exact ⟨c.toSchwartzMap d, s, fun _ => rfl⟩

theorem three_tests {U : Set E4} (hU : IsOpen U) {f : Test} (hf : HasCompactSupport f)
    (hu : tsupport f ⊆ U) :
    ∃ a b c : Test, (PositiveTest a ∧ tsupport a ⊆ U) ∧ (PositiveTest b ∧ tsupport b ⊆ U) ∧
      (PositiveTest c ∧ tsupport c ⊆ U) ∧
      f = a + Complex.I • b + (-(1 + Complex.I)) • c := by
  obtain ⟨χ, _, hχ, one, rr⟩ := Band.exists_cutoff hf.isCompact hU hu
  let M := SchwartzMap.seminorm ℂ 0 0 f
  let c := (M : ℂ) • χ
  have hM : 0 ≤ M := apply_nonneg _ _
  have sc : tsupport c ⊆ U := (tsupport_smul_sub _ _).trans hχ
  have pc : PositiveTest c := by
    intro x
    obtain ⟨r, hr, _, e⟩ := rr x
    simp only [c, SchwartzMap.smul_apply, e, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, and_true]
    exact mul_nonneg hM hr
  have maj (x : E4) : ‖f x‖ ≤ (c x).re := by
    by_cases hx : x ∈ tsupport f
    · simpa [c, one.self_of_nhdsSet x hx] using (SchwartzMap.norm_le_seminorm ℂ f x)
    · rw [image_eq_zero_of_nmem_tsupport hx, norm_zero]
      exact (pc x).1
  obtain ⟨r, sr, er⟩ := real_part Complex.reCLM f hf
  obtain ⟨t, st, et⟩ := real_part Complex.imCLM f hf
  refine ⟨r + c, t + c, c, ⟨?_, (within U).add_mem (sr.trans hu) sc⟩,
    ⟨?_, (within U).add_mem (st.trans hu) sc⟩, ⟨pc, sc⟩, ?_⟩
  · intro x
    have a := (abs_le.mp ((Complex.abs_re_le_norm (f x)).trans (maj x))).1
    simp [SchwartzMap.add_apply, er, (pc x).2]
    linarith
  · intro x
    have a := (abs_le.mp ((Complex.abs_im_le_norm (f x)).trans (maj x))).1
    simp [SchwartzMap.add_apply, et, (pc x).2]
    linarith
  · refine SchwartzMap.ext fun x => ?_
    apply Complex.ext <;> simp [er, et, SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, (pc x).2]

end PeriodicTests

#print axioms PeriodicTests.real_part
#print axioms PeriodicTests.three_tests
