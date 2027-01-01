import WeightTurn.Mirror

/-! We need the four reflections only after the onset for the weight being tested. No symmetry at all is required of the unused rows or of the original map before that onset. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap OrderedIndex

variable {tr : Trajectory} {J : Columns} {s : Region}
  {R : Renormalization tr} {A : Submodule ℂ Fam} {G : Set Label}

theorem realizes.priced (h : realizes R s J) : Priced tr s J := by
  intro d V v
  have b := isRen_fam R d V v.mem
  refine ⟨fun i N p γ => ?_,fun γ l ε he => ?_⟩
  · rw [← h d _ v i N p]
    exact b.1 i N γ
  obtain ⟨C,c⟩ := b.2 γ l ε he
  refine ⟨C,fun i N p => ?_⟩
  rw [← h d _ v i N p]
  exact c i N

theorem active_drop (h : realizes R s J) (m : mirrorActive s J)
    {d : ℕ} {V : Label} (v : PureWeight d V) {i N : ℕ} (p : s d i N) :
    discrepancy R V i N = ((2:ℂ) • familyQuarter (select d (J d V))) i N := by
  obtain ⟨B,b⟩ := exists_lift
  obtain ⟨S,e,_⟩ := build h.priced b
  have a := (glued_mirror b e).mpr m
  have g := realized e
  ext1 γ
  have x : rawQuarter (fam S V i N γ) - fam S (lQuarter V) i N γ =
      (2:ℂ) • rawQuarter (lower d γ.length (fam S V i N γ)) :=
    difference (of_covariant a i N) v γ
  rw [g _ _ v i N p,g _ _ v.phase i N p] at x
  change rawQuarter (fam R V i N γ) - fam R (lQuarter V) i N γ =
      (2:ℂ) • rawQuarter (lower d γ.length (J d V i N γ))
  rw [h _ _ v i N p,h _ _ v.phase i N p]
  exact x

def lowerTest (J : Columns) (A : Submodule ℂ Fam) : Prop :=
  ∀ d V, PureWeight d V → select d (J d V) ∈ A

theorem active_iff (b : Release s) (h : realizes R s J) (m : mirrorActive s J)
    (a : NullTwist.eventualZero ≤ A) (f : NullTwist.Stable A) :
    NullTwist.equivariant R A ↔ lowerTest J A := by
  rw [by_weight]
  refine forall_congr' fun d => forall_congr' fun V => forall_congr' fun v => ?_
  rw [← turn_iff f (select d (J d V))]
  have z : discrepancy R V - (2:ℂ) • familyQuarter (select d (J d V)) ∈ A := by
    apply a
    filter_upwards [b d] with i hi
    filter_upwards [hi] with N hn
    rw [Pi.sub_apply,Pi.sub_apply,active_drop h m v hn,sub_self]
  exact ⟨fun w => by simpa only [sub_sub_cancel] using A.sub_mem w z,
    fun w => by simpa only [sub_add_cancel] using A.add_mem z w⟩

theorem active_exterior (b : Release s) (h : realizes R s J) (m : mirrorActive s J)
    (g : Submodule.span ℂ G = ⊤) :
    NullTwist.exteriorTest R G ↔ lowerTest J (NullTwist.tails tr) :=
  (NullTwist.span_iff g).trans (active_iff b h m zero_tail NullTwist.tails_turn)

end WeightTurn

#print axioms WeightTurn.realizes.priced
#print axioms WeightTurn.active_drop
#print axioms WeightTurn.active_iff
#print axioms WeightTurn.active_exterior
