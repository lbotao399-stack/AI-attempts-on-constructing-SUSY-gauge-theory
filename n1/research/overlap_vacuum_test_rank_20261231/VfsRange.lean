import VfsClaim

/-!
# Put finitely many test supports in a single positive window
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}
open SectorMoments (labels form Counts Width)
variable {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}

theorem enlarge (s : Finset Trial) : ∃ w, inRange s w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨1,1,zero_lt_one,le_rfl⟩,by simp [inRange]⟩
  | @insert i s _ ih =>
    obtain ⟨w,a⟩ := ih
    let W : Window := ⟨min i.1.lo w.lo,max i.1.hi w.hi,lt_min i.1.pos w.pos,
      (min_le_left _ _).trans (i.1.bound.trans (le_max_left _ _))⟩
    refine ⟨W,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|b
    · exact ⟨min_le_left _ _,le_max_left _ _⟩
    · exact ⟨(min_le_right _ _).trans (a j b).1,(a j b).2.trans (le_max_right _ _)⟩

def fit (w : Window) (i : Trial) (l : w.lo ≤ i.1.lo ∧ i.1.hi ≤ w.hi) : Probe w :=
  ⟨i.2.f,i.2.compact,i.2.mass,fun x hx =>
    ⟨l.1.trans (i.2.times x hx).1,(i.2.times x hx).2.trans l.2⟩⟩

theorem arrange (s : Finset Trial) :
    ∃ (w : Window) (P : Fin s.card → Probe w), ∀ i ∈ s, ∃ j, (P j).f = i.2.f := by
  obtain ⟨w,a⟩ := enlarge s
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨w,fun j => fit w (e j).val (a _ (e j).property),fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  exact ⟨j,congrArg (fun t : ↥s => t.val.2.f) hj⟩

#print axioms VacuumTestsFree.enlarge
#print axioms VacuumTestsFree.fit
#print axioms VacuumTestsFree.arrange
end VacuumTestsFree
