import D4Bridge.TestComplete
import GoT.Lib.Band

/-!
# The test-index obstruction in a direct H1 application

For a chart indexed by all real Schwartz functions and using the actual
real and imaginary parts, surjectivity from compact real tests is false.
The proof uses completeness in the Schwartz topology and no model of
the physical field. The second part constructs the compact index.
-/

noncomputable section

open scoped SchwartzMap Uniformity ComplexConjugate Topology
open GoT Set Filter

namespace SectorGap.TestSupport

theorem noncompact : ∃ f : Test, ¬ HasCompactSupport f := by
  classical
  letI : (𝓤 Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  letI : CompleteSpace Test := XuGap.NativeSchwartz.test_complete E4
  let x (n : ℕ) : E4 := EuclideanSpace.single 0 (n : ℝ)
  let S (n : ℕ) : Submodule ℂ Test := LinearMap.ker (SchwartzMap.delta ℂ ℂ (x n)).toLinearMap
  have closed (n) : IsClosed (S n : Set Test) :=
    ContinuousLinearMap.isClosed_ker (SchwartzMap.delta ℂ ℂ (x n))
  by_contra hall
  have all (f : Test) : HasCompactSupport f := by
    by_contra bad
    exact hall ⟨f,bad⟩
  have cover : (⋃ n, (S n : Set Test)) = univ := by
    refine eq_univ_of_forall fun f => ?_
    obtain ⟨C, hC⟩ := (all f).isCompact.isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change f (x n) = 0
    by_contra bad
    apply hn.not_le
    simpa only [x, EuclideanSpace.norm_single, Real.norm_eq_abs, Nat.abs_cast] using
      hC (x n) (subset_tsupport f bad)
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  have top := (S n).eq_top_of_nonempty_interior' hn
  obtain ⟨f, _, _, h, _⟩ := Band.exists_cutoff (isCompact_singleton (x := x n))
    isOpen_univ (subset_univ _)
  have zero : f (x n) = 0 := show f ∈ S n by rw [top]; exact Submodule.mem_top
  have one : f (x n) = 1 :=
    (eventually_nhdsSet_iff_forall.mp h (x n) (mem_singleton _)).self_of_nhds
  exact zero_ne_one (zero.symm.trans one)

abbrev RealSlot := {f : Test // ∀ x, conj (f x) = f x}
abbrev Compact := {i : RealSlot // HasCompactSupport i.val}

def Parts (p : Test → RealSlot × RealSlot) : Prop :=
  ∀ f x, f x = (p f).1.1 x + Complex.I * (p f).2.1 x

variable {p : Test → RealSlot × RealSlot}

theorem coordinates (h : Parts p) (f : Test) (x : E4) :
    (p f).1.val x = ((f x).re : ℂ) ∧ (p f).2.val x = ((f x).im : ℂ) := by
  have r (g : RealSlot) : (g.val x).im = 0 := Complex.conj_eq_iff_im.mp (g.property x)
  have re := congrArg Complex.re (h f x)
  have im := congrArg Complex.im (h f x)
  simp [r] at re im
  exact ⟨Complex.ext (by simpa using re.symm) (by simp [r]),
    Complex.ext (by simpa using im.symm) (by simp [r])⟩

theorem compact_parts (h : Parts p) (f : Test) (hf : HasCompactSupport f) :
    HasCompactSupport (p f).1.val ∧ HasCompactSupport (p f).2.val := by
  have e1 : ⇑(p f).1.val = (fun z : ℂ => (z.re : ℂ)) ∘ f :=
    funext fun x => (coordinates h f x).1
  have e2 : ⇑(p f).2.val = (fun z : ℂ => (z.im : ℂ)) ∘ f :=
    funext fun x => (coordinates h f x).2
  rw [e1, e2]
  exact ⟨hf.comp_left (by simp), hf.comp_left (by simp)⟩

theorem not_onto (h : Parts p) :
    ¬ (∀ i : RealSlot, ∃ f : Test, HasCompactSupport f ∧ (∀ x, conj (f x) = f x) ∧
      (p f).1 = i) := by
  intro all
  have compact (i : RealSlot) : HasCompactSupport i.val := by
    obtain ⟨f, hf, _, rfl⟩ := all i
    exact (compact_parts h f hf).1
  obtain ⟨f, hf⟩ := noncompact
  apply hf
  have e : ⇑f = ⇑(p f).1.val + (fun _ => Complex.I) * ⇑(p f).2.val := funext (h f)
  rw [e]
  exact (compact _).add (compact (p f).2).mul_left

/-- Values outside the compact source class have no sampling equation.
Use the canonical zero test there. -/
def trim (i : RealSlot) : Compact := by
  classical
  exact if h : HasCompactSupport i.val then ⟨i, h⟩
    else ⟨⟨0, fun x => by simp⟩, HasCompactSupport.zero (α := E4) (β := ℂ)⟩

theorem trim_eq {i : RealSlot} (hi : HasCompactSupport i.val) : (trim i).val = i := by
  simp [trim, hi]

def restrict (p : Test → RealSlot × RealSlot) (f : Test) : Compact × Compact :=
  (trim (p f).1, trim (p f).2)

theorem restrict_eq (h : Parts p) (f : Test) (hf : HasCompactSupport f) :
    (restrict p f).1.val = (p f).1 ∧ (restrict p f).2.val = (p f).2 :=
  ⟨trim_eq (compact_parts h f hf).1, trim_eq (compact_parts h f hf).2⟩

theorem onto (h : Parts p) (i : Compact) :
    ∃ f : Test, HasCompactSupport f ∧ (∀ x, conj (f x) = f x) ∧ (restrict p f).1 = i := by
  refine ⟨i.val.val, i.property, i.val.property, Subtype.ext ?_⟩
  rw [(restrict_eq h _ i.property).1]
  apply Subtype.ext
  ext x
  rw [(coordinates h _ x).1]
  exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp (i.val.property x)])

end SectorGap.TestSupport

#print axioms SectorGap.TestSupport.noncompact
#print axioms SectorGap.TestSupport.not_onto
#print axioms SectorGap.TestSupport.onto
