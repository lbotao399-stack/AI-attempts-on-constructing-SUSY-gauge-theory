import XuGap.Sprint19HardDecisions

/-!
# One finite signed roster before any rooting or collapse

J indexes complete ordered occurrences, with multiplicity. A repeated
query has one answer on a history even when required by different
occurrences. The test list may include negative answers and queries that
leave no numerical trace in a collapsed summand.
-/

noncomputable section
namespace XuGap.Sprint19
open MeasureTheory Real

variable {J Q Ω E : Type*}

/-- The expected bit can be false. Presence and absence tests have equal status. -/
structure Roster (J Q : Type*) where
  tests : J → Finset Q
  expected : J → Q → Bool

namespace Roster

variable (L : Roster J Q) (b c : Ω → Q → Bool)

def accepts (j : J) (z : Ω) : Prop :=
  ∀ q ∈ L.tests j, b z q = L.expected j q

def disagreement : Set Ω := {z | ∃ j, ∃ q ∈ L.tests j, b z q ≠ c z q}

theorem accepts_iff {z : Ω} (hz : z ∉ L.disagreement b c) (j : J) :
    L.accepts b j z ↔ L.accepts c j z := by
  have same (q : Q) (hq : q ∈ L.tests j) : b z q = c z q :=
    by_contra fun hn => hz ⟨j, q, hq, hn⟩
  constructor
  · intro h q hq
    exact (same q hq).symm.trans (h q hq)
  · intro h q hq
    exact (same q hq).trans (h q hq)

theorem measurable_disagreement [MeasurableSpace Ω] [Fintype J]
    (hb : ∀ q, Measurable fun z => b z q) (hc : ∀ q, Measurable fun z => c z q) :
    MeasurableSet (L.disagreement b c) := by
  have e : L.disagreement b c =
      ⋃ j, ⋃ q ∈ L.tests j, {z | b z q ≠ c z q} := by
    ext z
    simp [disagreement]
  rw [e]
  exact MeasurableSet.iUnion fun j => (L.tests j).measurableSet_biUnion
    (fun q _ => (hb q).prodMk (hc q) (Set.to_countable {p : Bool × Bool | p.1 ≠ p.2}).measurableSet)

variable [NormedAddCommGroup E] (raw : J → Ω → E) (owner : J → E)

open scoped Classical in
/-- Extraction with the original subtraction on the rejected branch. -/
def restored (j : J) (z : Ω) : E :=
  owner j + (if L.accepts b j z then raw j z - owner j else 0) -
    (if L.accepts b j z then 0 else owner j)

open scoped Classical in
theorem restored_eq (j : J) (z : Ω) :
    L.restored b raw owner j z = if L.accepts b j z then raw j z else 0 := by
  by_cases h : L.accepts b j z
  · simp only [restored, if_pos h]
    abel
  · simp [restored, h]

variable [Fintype J]

def total (z : Ω) : E := ∑ j, L.restored b raw owner j z

/-- No termwise absolute-value bound. Only accepted values on the matched
histories are compared, with the same A subtraction used in each geometry. -/
theorem total_eq (other : J → Ω → E) {z : Ω} (hz : z ∉ L.disagreement b c)
    (hv : ∀ j, L.accepts b j z → raw j z = other j z) :
    L.total b raw owner z = L.total c other owner z := by
  apply Finset.sum_congr rfl
  intro j _
  rw [restored_eq, restored_eq]
  by_cases h : L.accepts b j z
  · rw [if_pos h, if_pos ((L.accepts_iff b c hz j).mp h), hv j h]
  · rw [if_neg h, if_neg (mt (L.accepts_iff b c hz j).mpr h)]

variable {I G R : Type*} [DecidableEq G] [Fintype R] [Fintype I] [DecidableEq I]
  [MeasurableSpace Ω] [NormedSpace ℝ E] {H : History I Ω}
  {w : Windows I G} {A P : Rows G R} {a k u K : ℝ} {ε δ S : I → ℝ}

/-- Matched complete columns and matched compulsory decisions suffice.
There is no closeness hypothesis on any global precision. -/
theorem matched_read (other : J → Ω → E) (hw : w.Agree A P)
    (hA : Band (w.cov A) k u) (hP : Band (w.cov P) k u)
    (hd : ∀ᵐ z ∂H.base, z ∉ L.disagreement b c)
    (hv : ∀ᵐ z ∂H.base, ∀ j, L.accepts b j z → raw j z = other j z) :
    H.read (hA.chart (w.mean A)) a (L.total b raw owner) =
      H.read (hP.chart (w.mean P)) a (L.total c other owner) := by
  apply hw.read_eq hA hP
  filter_upwards [hd, hv] with z hz he
  exact L.total_eq b c raw owner other hz he

/-- A changed hard predicate is charged by the two native probabilities
of one joint event. Off that event the signed numerical changes are kept. -/
theorem changed_read [Fintype G] (other : J → Ω → E) (ha : 0 < a)
    (hw : w.Control A P K ε δ S) (hA : Band (w.cov A) k u) (hP : Band (w.cov P) k u)
    (hb : ∀ q, Measurable fun z => b z q) (hc : ∀ q, Measurable fun z => c z q)
    (hf : H.FiniteRead (hA.chart (w.mean A)) a (L.total b raw owner))
    (hg : H.FiniteRead (hP.chart (w.mean P)) a (L.total c other owner)) :
    let X := hA.chart (w.mean A)
    let Y := hP.chart (w.mean P)
    let F := L.total b raw owner
    let B := L.total c other owner
    let D := L.disagreement b c
    ‖H.read X a F - H.read Y a B‖ ≤
      √((budget a k K ε δ S / 2 + (H.massOn X a D + H.massOn Y a D)) *
        (H.second X a F + H.second Y a B)) + H.retained X Y a D F B :=
  History.compare_hard ha hf hg (L.measurable_disagreement b c hb hc)
    (hw.entropy_price ha hA hP)

theorem changed_tests_only [Fintype G] (other : J → Ω → E) (ha : 0 < a)
    (hw : w.Control A P K ε δ S) (hA : Band (w.cov A) k u) (hP : Band (w.cov P) k u)
    (hb : ∀ q, Measurable fun z => b z q) (hc : ∀ q, Measurable fun z => c z q)
    (hf : H.FiniteRead (hA.chart (w.mean A)) a (L.total b raw owner))
    (hg : H.FiniteRead (hP.chart (w.mean P)) a (L.total c other owner))
    (hv : ∀ z ∉ L.disagreement b c, ∀ j, L.accepts b j z → raw j z = other j z) :
    let X := hA.chart (w.mean A)
    let Y := hP.chart (w.mean P)
    let F := L.total b raw owner
    let B := L.total c other owner
    let D := L.disagreement b c
    ‖H.read X a F - H.read Y a B‖ ≤
      √((budget a k K ε δ S / 2 + (H.massOn X a D + H.massOn Y a D)) *
        (H.second X a F + H.second Y a B)) := by
  have h := L.changed_read b c raw owner other ha hw hA hP hb hc hf hg
  have eq : ∀ z ∉ L.disagreement b c, L.total b raw owner z = L.total c other owner z :=
    fun z hz => L.total_eq b c raw owner other hz (hv z hz)
  dsimp only at h ⊢
  rwa [H.retained_zero _ _ _ eq, add_zero] at h

end Roster
end XuGap.Sprint19

#print axioms XuGap.Sprint19.Roster.accepts_iff
#print axioms XuGap.Sprint19.Roster.measurable_disagreement
#print axioms XuGap.Sprint19.Roster.restored_eq
#print axioms XuGap.Sprint19.Roster.total_eq
#print axioms XuGap.Sprint19.Roster.matched_read
#print axioms XuGap.Sprint19.Roster.changed_read
#print axioms XuGap.Sprint19.Roster.changed_tests_only
