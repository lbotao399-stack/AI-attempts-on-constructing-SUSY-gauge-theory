import WeightTurn.Active
import WeightTurn.Erase
import WeightTurn.Sharp
import WeightTurn.Windows
import NullTwist.Endpoint

/-! The conclusion concerns the supplied ordered fields themselves. The column description need hold only on the released lattices, with no change of vacuum or of representatives. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
open LatticeDag.Ordered LatticeDag.FieldNodes LatticeDag.Xi LatticeGap.Xi
open LatticeDag.OneMap OrderedIndex
namespace WeightTurn

variable {P : Programme} {o : Ordered.Fields P} {G : Set Label}
  {s : Region} {J : Columns} {A : Submodule ℂ Fam}

theorem turn_of_columns (b : Release s) (h : realizes o.R0 s J)
    (t : turnActive s J) : NullTwist.exteriorTest o.R0 G := by
  have q := (release_iff b h (A := NullTwist.eventualZero) le_rfl).mpr (active_tail b t)
  exact NullTwist.equivariant.on_generators (fun V => zero_tail (q V)) G

theorem relative (b : Release s) (h : realizes o.R0 s J) (m : mirrorActive s J)
    (f : NullTwist.Stable A) (a : ∀ V ∈ seeds G, fam o.R0 V ∈ A)
    (p : lowerTest J (NullTwist.radical P.tr A)) :
    Relative o G ∧ ChargeTwo P G (zeroWords o) := by
  have e := (active_iff b h m (zero_tail.trans (NullTwist.tails_le A))
    (NullTwist.stable_radical f)).mpr p
  have u : NullTwist.compatible o.R0 G A := e.on_generators G
  exact ⟨NullTwist.signed u f a,NullTwist.charge u f a⟩

theorem charge (b : Release s) (h : realizes o.R0 s J) (m : mirrorActive s J)
    (p : lowerTest J (NullTwist.tails P.tr)) : ChargeTwo P G (zeroWords o) :=
  (relative b h m (A := ⊤) (G := G) (fun _ _ => Submodule.mem_top)
    (fun _ _ => Submodule.mem_top) (fun d V v => NullTwist.tails_le ⊤ (p d V v))).2

theorem bound (b : Release s) (h : realizes o.R0 s J)
    (t : turnActive s J) : ChargeTwo P G (zeroWords o) :=
  NullTwist.charge (o := o) ((turn_of_columns (G := G) b h t).separated ⊤)
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)

end WeightTurn

#print axioms WeightTurn.turn_of_columns
#print axioms WeightTurn.relative
#print axioms WeightTurn.charge
#print axioms WeightTurn.bound
