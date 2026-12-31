import SectorGap.ExactModes

/-!
# Which discrepancies can be removed by an exact correction?

The scalar tests take place after removing the image of the charge
by a fixed linear projection. They are equivalent to comparison
modulo exact labels for every finite part. No coefficients, scaling
laws or limits of a primitive are supplied.
-/

noncomputable section
open Filter Topology XuGap
namespace SectorGap
variable {I V : Type} [AddCommGroup V] [Module ℂ V] {q : Module.End ℂ V}

namespace Modes
variable (P : Separated I V) (A B : Modes V)

def Exact (q : Module.End ℂ V) : Prop :=
  ∀ L : FinitePart, A.part L - B.part L ∈ LinearMap.range q

def Detected (s : Splitting q) (K : Finset I) : Prop :=
  Reads P ((A.diff B).acted s.rest).support K

def Tested (s : Splitting q) (K : Finset I) : Prop :=
  ∀ i ∈ K, Tendsto (fun t => P.eval i (s.rest (A.sample t - B.sample t))) atTop (𝓝 0)

theorem choose_tests (s : Splitting q) :
    ∃ K : Finset I, K.card ≤ A.n + B.n ∧ Detected P A B s K :=
  ((A.diff B).acted s.rest).test_size P

theorem test_law (s : Splitting q) (ℓ : V →ₗ[ℂ] ℂ) (L : FinitePart) :
    L.value (fun t => ℓ (s.rest (A.sample t - B.sample t))) =
      ℓ (s.rest (A.part L - B.part L)) := by
  simpa only [acted_sample,acted_part,diff_sample,diff_part] using
    ((A.diff B).acted s.rest).value L ℓ

theorem exact_iff (s : Splitting q) {K : Finset I} (k : Detected P A B s K) :
    Exact A B q ↔ Tested P A B s K := by
  constructor
  · intro h i _
    refine (FinitePartTest.exact_iff _ _).mp fun L => ?_
    obtain ⟨y,b⟩ := h L
    rw [test_law,← b,s.exact_zero,map_zero]
  · intro h L
    rw [← s.ker,LinearMap.mem_ker]
    have t := ((A.diff B).acted s.rest).part_mem L
    rw [acted_part,diff_part] at t
    apply k _ t
    intro i hi
    rw [← test_law]
    exact L.limit (h i hi)

/-- Every linear combination of the old labels is allowed here,
even if the charge is neither closed nor injective on any larger
space. The statement uses only algebraic labels. -/
theorem dual_iff :
    Exact A B q ↔ ∀ ℓ : V →ₗ[ℂ] ℂ, (∀ v, ℓ (q v) = 0) →
      Tendsto (fun t => ℓ (A.sample t - B.sample t)) atTop (𝓝 0) := by
  have law (ℓ : V →ₗ[ℂ] ℂ) (L : FinitePart) :
      L.value (fun t => ℓ (A.sample t - B.sample t)) = ℓ (A.part L - B.part L) := by
    simpa only [diff_sample,diff_part] using (A.diff B).value L ℓ
  constructor
  · intro h ℓ t
    refine (FinitePartTest.exact_iff _ _).mp fun L => ?_
    obtain ⟨y,b⟩ := h L
    rw [law,← b,t]
  · intro h L
    by_contra no
    obtain ⟨ℓ,a,b⟩ := FinitePartTest.separate (LinearMap.range q) no
    exact b ((law ℓ L).symm.trans (L.limit (h ℓ fun v => a _ ⟨v,rfl⟩)))

/-- This lift has exactly the two old blocks of radial coefficients.
Only its labels are new. -/
def repair (s : Splitting q) : Modes V := (A.diff B).acted s.lift

theorem holds (s : Splitting q) (h : Exact A B q) (L : FinitePart) :
    q ((A.repair B s).part L) = A.part L - B.part L := by
  rw [repair,acted_part,diff_part]
  obtain ⟨y,b⟩ := h L
  rw [← b,s.right]

theorem repaired (s : Splitting q) (h : Exact A B q) (ℓ : V →ₗ[ℂ] ℂ) :
    Tendsto (fun t => ℓ (A.sample t) - ℓ (B.sample t) - ℓ (q ((A.repair B s).sample t)))
      atTop (𝓝 0) := by
  apply (FinitePartTest.exact_iff _ _).mp
  intro L
  change L.value ((fun t => ℓ (A.sample t)) - (fun t => ℓ (B.sample t)) -
    (fun t => (ℓ.comp q) ((A.repair B s).sample t))) = 0
  rw [map_sub,map_sub,A.value,B.value,Modes.value,LinearMap.comp_apply,holds _ _ _ h,
    map_sub,sub_self]

end Modes
end SectorGap

#print axioms SectorGap.Modes.choose_tests
#print axioms SectorGap.Modes.test_law
#print axioms SectorGap.Modes.exact_iff
#print axioms SectorGap.Modes.dual_iff
#print axioms SectorGap.Modes.holds
#print axioms SectorGap.Modes.repaired
