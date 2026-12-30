import XuGap.WardAdaptiveGate
import XuGap.WardAdaptiveBucket

/-!
# A finite grid of Borel cells at the original mass and regulator
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01
open Function
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {n : ℕ} [NeZero n] (β m : ℝ)

abbrev Key (J N : ℕ) := Fin (J+1) × Fin (N+1)

variable {b : ℝ} {J : ℕ}

def cell (b : ℝ) (i : Key J (slotCount n)) : Set (Config n) :=
  firstHit (gate β m b) i.1.val ∩
    firstHit (bucket β m (radius b i.1.val ^ 2)) i.2.val

theorem cell_measurable (e : Even n) (hb : 0 < b) (i : Key J (slotCount n)) :
    MeasurableSet (cell (n := n) β m b i) :=
  (firstHit_measurable _ (gate_measurable β m hb) _).inter
    (firstHit_measurable _ (bucket_measurable β m e _) _)

theorem pairwise_cells (b : ℝ) : Pairwise (Disjoint on cell (n := n) (J := J) β m b) := by
  rintro ⟨j,k⟩ ⟨l,r⟩ h
  apply Set.disjoint_left.mpr
  intro U h₁ h₂
  have he : j = l := Fin.ext (firstHit_unique _ h₁.1 h₂.1)
  subst l
  have hf : k = r := Fin.ext (firstHit_unique _ h₁.2 h₂.2)
  subst r
  exact h rfl

theorem cover (e : Even n) (hm : 0 < m) (hu : m ≤ 1) (hb : 0 < b)
    (hs : 2*b^2 < 1) (he : EndAt (slotCount n) m b J) :
    (⋃ i : Key J (slotCount n), cell (n := n) β m b i) = Set.univ := by
  refine Set.eq_univ_of_forall fun U => ?_
  obtain ⟨j,hj⟩ := firstHit_found _ (gate_terminal β m hm hu hb he U)
  have hx := slot_range hb hs j.val
  obtain ⟨k,hk⟩ := firstHit_found _ (bucket_terminal β m e hm.le hu hx.1 hx.2 U)
  exact Set.mem_iUnion.mpr ⟨(j,k),hj,hk⟩

#print axioms XuGap.WardAdaptive.Key
#print axioms XuGap.WardAdaptive.cell
#print axioms XuGap.WardAdaptive.cell_measurable
#print axioms XuGap.WardAdaptive.pairwise_cells
#print axioms XuGap.WardAdaptive.cover

end XuGap.WardAdaptive
