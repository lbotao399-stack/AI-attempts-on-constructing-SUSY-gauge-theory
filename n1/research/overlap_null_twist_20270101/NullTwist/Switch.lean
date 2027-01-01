import NullTwist.Tails
import NullTwist.Readings

/-! Use the same choice on all labels of a level at each cutoff. Both maps obey the bounds for every level, even when this choice fails permanently at a larger level. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable {tr : Trajectory} {R S : Renormalization tr}

def fits (R S : Renormalization tr) (n i N : ℕ) : Prop :=
  Label.dim n ≤ (kernelAt tr i N).comap (fam S - fam R)

open scoped Classical in
def switchMap (R S : Renormalization tr) (n : ℕ) : Label →ₗ[ℂ] Fam where
  toFun V i N := if fits R S n i N then fam S V i N else fam R V i N
  map_add' V W := by funext i N; simp only [map_add,Pi.add_apply]; split <;> rfl
  map_smul' c V := by funext i N; simp only [map_smul,Pi.smul_apply,RingHom.id_apply]; split <;> rfl

open scoped Classical in
theorem switch_apply (n : ℕ) (V : Label) (i N : ℕ) :
    switchMap R S n V i N = if fits R S n i N then fam S V i N else fam R V i N := rfl

theorem isRen_switch (n : ℕ) : IsRen tr (switchMap R S n) := by
  intro k V hV
  have r := isRen_fam R k V hV
  have s := isRen_fam S k V hV
  constructor
  · intro i N γ
    rw [switch_apply]
    split
    · exact s.1 i N γ
    · exact r.1 i N γ
  · intro γ l ε hε
    obtain ⟨C,hC⟩ := r.2 γ l ε hε
    obtain ⟨D,hD⟩ := s.2 γ l ε hε
    refine ⟨max C D, fun i N => ?_⟩
    rw [switch_apply]
    split
    · exact (hD i N).trans (mul_le_mul_of_nonneg_right (le_max_right C D)
        (Real.rpow_nonneg (tr.a_pos _).le _))
    · exact (hC i N).trans (mul_le_mul_of_nonneg_right (le_max_left C D)
        (Real.rpow_nonneg (tr.a_pos _).le _))

theorem switch_same (n : ℕ) (V : Label) (hV : V ∈ Label.dim n) :
    same tr (switchMap R S n V) (fam R V) := by
  intro i N γ U x
  rw [switch_apply]
  split
  next h =>
    have w : fam S V - fam R V ∈ kernelAt tr i N := h hV
    simpa only [Pi.sub_apply,Finsupp.sub_apply,map_sub,sub_eq_zero] using w γ U x
  next => rfl

def eventuallyRaw (F G : Fam) : Prop := ∀ᶠ i in atTop, ∀ᶠ N in atTop, F i N = G i N

theorem switch_raw (h : ∀ V, fam S V - fam R V ∈ tails tr) (n : ℕ) (V : Label) :
    eventuallyRaw (switchMap R S n V) (fam S V) := by
  filter_upwards [tails_on_level (fam S - fam R) h n] with i hi
  filter_upwards [hi] with N hn
  exact (switch_apply n V i N).trans (if_pos hn)

end NullTwist

#print axioms NullTwist.switch_apply
#print axioms NullTwist.isRen_switch
#print axioms NullTwist.switch_same
#print axioms NullTwist.switch_raw
