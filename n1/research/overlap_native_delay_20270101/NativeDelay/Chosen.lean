import NativeDelay.Tests
import NativeDelay.Agreement

/-! The selected renormalization can be tested modulo the pointwise exterior kernel, with one common history per row family. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open WeightTurn Recon.Quarter
variable {tr : Trajectory} {P : Panels tr} {D : Renormalization tr}
  {d i N : ℕ} {v : Label}

def Verified (D : Renormalization tr) (P : Panels tr) :=
  ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∃ u : cells P d i N,
    PhysicalTurn ((P d i).run d i N u) ∧
    ∀ k, integrated ((P d i).run d i N u).weighted D i (roster d k)

theorem Verified.fields (a : Verified D P) :
    NullTwist.equivariant D (NullTwist.tails tr) := by
  apply WeightTurn.by_weight.mpr
  intro m v p
  filter_upwards [a m] with i h
  filter_upwards [h] with N e
  obtain ⟨u,g,q⟩ := e
  exact local_turn _ g.rotates
    (fun k => (integrated_iff _ g.rotates.1 (roster_pure m k)).mp (q k)) p

theorem Verified.exterior (a : Verified D P) (G : Set Label) : NullTwist.exteriorTest D G :=
  a.fields.on_generators G

theorem Implements.verified (h : Implements D (cells P) (actual P)) (a : Active P) :
    Verified D P := by
  intro m
  filter_upwards [h m,a m] with i c t
  filter_upwards [c,t] with N e b
  obtain ⟨u,g⟩ := b
  refine ⟨u,g,fun k => (integrated_iff _ g.rotates.1 (roster_pure m k)).mpr ?_⟩
  have x := e u _ (roster_pure m k)
  change D.ren i N _ = (P m i).rows m _ i N at x
  rw [(P m i).on u] at x
  intro γ U y
  change OrderedIndex.exterior _ (LatticeGap.polyAt (tr.a N) U y
    ((D.ren i N (roster m k) - ((P m i).run m i N u).weighted.native (roster m k)) γ)) = 0
  rw [x,sub_self,Finsupp.zero_apply,map_zero,map_zero]

open LatticeDag

theorem Verified.charge {T : LatticeGap.Programme} {o : Ordered.Fields T}
    {W : Panels T.tr} {A : BoundsSplit.Notes T.tr} (a : Verified o.R0 W) :
    ChargeTwo T A.G (zeroWords o) :=
  NullTwist.exterior_charge (D := A) (o := o) (a.exterior A.G)

end NativeDelay

#print axioms NativeDelay.Verified.fields
#print axioms NativeDelay.Verified.exterior
#print axioms NativeDelay.Implements.verified
#print axioms NativeDelay.Verified.charge
