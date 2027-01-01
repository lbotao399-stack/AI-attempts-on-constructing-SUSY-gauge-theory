import WeightTurn.Change
import WeightTurn.Visible
import WeightTurn.Extract
import NullTwist.Criterion

/-! Sharpness in the original coefficient class. The added scalar survives the exterior map for every link configuration at every site. The example makes no claim on continuum correlations. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open OrderedIndex LatticeDag.OneMap
namespace WeightTurn

variable {tr : Trajectory} {R S : Renormalization tr}

theorem outside (tr : Trajectory) : scalarRow ∉ NullTwist.tails tr := by
  intro q
  obtain ⟨i,g⟩ := q.exists
  obtain ⟨N,h⟩ := g.exists
  let x : Site (tr.size i N) := 0
  let U : Config (tr.size i N) := fun _ => 1
  have e := h [] U x
  rw [scalarRow,Finsupp.single_eq_same] at e
  exact visible (tr.a_pos N) U x e

theorem obstruction (a : Aligned R) (w : fam S plaquette = fam R plaquette + scalarRow)
    {G : Set Label} (g : Submodule.span ℂ G = ⊤) :
    ¬ NullTwist.exteriorTest S G := by
  intro h
  have e := ((NullTwist.span_iff g).mp h) plaquette
  rw [face_phase,w,map_add,← (aligned_iff _).mp a,face_phase,scalar_move] at e
  apply outside tr
  convert Submodule.smul_mem (NullTwist.tails tr) (-1/2:ℂ) e using 1
  module

def leadingSame (R S : Renormalization tr) : Prop :=
  ∀ d V, PureWeight d V → ∀ i N γ m, m + 2 * List.length γ = d →
    entry R i N V γ m = entry S i N V γ m

theorem leading_fixed (w : ∀ V, part 8 V = 0 → fam S V = fam R V)
    (p : ∀ V, ∃ z : ℂ, fam S V = fam R V + z • scalarRow) : leadingSame R S := by
  intro d V h i N γ m top
  by_cases e : d = 8
  · obtain ⟨z,hz⟩ := p V
    change piece m (fam R V i N γ) = piece m (fam S V i N γ)
    rw [hz,Pi.add_apply,Pi.add_apply,Finsupp.add_apply,Pi.smul_apply,Pi.smul_apply,
      Finsupp.smul_apply,map_add,map_smul]
    by_cases b : γ = []
    · subst γ
      simp only [List.length_nil] at top
      rw [scalarRow,Finsupp.single_eq_same,above density_mem.1 (by omega : 6 < m),
        smul_zero,add_zero]
    · rw [scalarRow,Finsupp.single_eq_of_ne (Ne.symm b),map_zero,smul_zero,add_zero]
  have z : part 8 V = 0 :=
    (congrArg (part 8) (show part d V = V from h).symm).trans
      ((part_part _ _ _).trans (if_neg e))
  change piece m (fam R V i N γ) = piece m (fam S V i N γ)
  rw [w _ z]

theorem sharp (tr : Trajectory) :
    ∃ R S : Renormalization tr, Covariant R ∧ Covariant S ∧ Aligned R ∧ leadingSame R S ∧
      (∀ V, part 8 V = 0 → fam S V = fam R V) ∧
      (∀ V, ∃ z : ℂ, fam S V = fam R V + z • scalarRow) ∧
      fam S plaquette = fam R plaquette + scalarRow ∧
      ∀ G : Set Label, Submodule.span ℂ G = ⊤ → ¬ NullTwist.exteriorTest S G := by
  obtain ⟨J,h⟩ := exists_lift
  obtain ⟨S,c,w,p,e⟩ := change _ (bare_covariant tr h)
  exact ⟨_,S,bare_covariant tr h,c,bare_aligned tr h,leading_fixed w p,w,p,e,
    fun _ g => obstruction (bare_aligned tr h) e g⟩

end WeightTurn

#print axioms WeightTurn.outside
#print axioms WeightTurn.obstruction
#print axioms WeightTurn.leading_fixed
#print axioms WeightTurn.sharp
