import VisibleFlow.Chart

/-! Only pure inputs are used at a fixed weight. The native field comparison and the two eventual quantifiers are unchanged. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
namespace VisibleFlow

variable {tr : Trajectory} {R : Renormalization tr} {d i N : ℕ} {C : Chart d}

theorem preserve (h : Works C) :
    ∃ U : Chart d, U.good ∧ ∀ v, WeightTurn.PureWeight d v →
        (recorded R i N C v ↔ recorded R i N U v) := by
  obtain ⟨U,g,k,_,_,a⟩ := representative C h
  refine ⟨U,g,fun v p => ?_⟩
  unfold recorded
  rw [k]
  exact exists_congr fun y => and_congr_left' (a v p y)

theorem recorded_iff (h : Ready C.initial) {v : Label} (p : WeightTurn.PureWeight d v) :
    recorded R i N C v ↔ margin R C v ∈ NullTwist.kernelAt tr i N := by
  constructor
  · rintro ⟨y,m,e⟩
    rw [(solve _ h p y).mp m] at e
    exact e
  · intro k
    exact ⟨_,(solve C h p _).mpr rfl,k⟩

theorem fixed (h : Ready C.initial) :
    records R i N C ↔ ∀ k, recorded R i N C (roster d k) := by
  refine ⟨fun u k => u _ (roster_pure d k),fun u => ?_⟩
  have e : Space d ≤ (NullTwist.kernelAt tr i N).comap (margin R C) := by
    rw [← exact_span,Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    exact (recorded_iff h (roster_pure d k)).mp (u k)
  exact fun v p => (recorded_iff h p).mpr (e ((pure_iff _ _).mp p))

def Measured (R : Renormalization tr) :=
  ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    ∃ C : Chart d, Works C ∧ ∀ k, recorded R i N C (roster d k)

theorem Measured.supplied (h : Measured R) : Supplied R := by
  intro m
  filter_upwards [h m] with j u
  filter_upwards [u] with n v
  obtain ⟨D,g,hits⟩ := v
  obtain ⟨U,a,b⟩ := preserve (R := R) (i := j) (N := n) g
  exact ⟨U,a,fun k => (b _ (roster_pure m k)).mp (hits k)⟩

theorem measured_iff : Measured R ↔ LevelFlow.Supplied R := by
  refine ⟨Measured.supplied,fun h m => ?_⟩
  filter_upwards [h m] with j u
  filter_upwards [u] with n v
  obtain ⟨D,g,hits⟩ := v
  exact ⟨D,from_good D g,hits⟩

end VisibleFlow

#print axioms VisibleFlow.preserve
#print axioms VisibleFlow.recorded_iff
#print axioms VisibleFlow.fixed
#print axioms VisibleFlow.Measured.supplied
#print axioms VisibleFlow.measured_iff
