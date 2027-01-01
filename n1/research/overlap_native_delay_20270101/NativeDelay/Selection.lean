import NativeDelay.Realize

/-! One delayed region can enforce any countable set of additional cell tests indexed by the weight, provided each weight has a full tail of successes. -/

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

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}
variable {T : Region}

def Holds (E T : Region) :=
  ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop, E d i N → T d i N

theorem inherit_price {F : Region} (a : Priced tr E J)
    (h : ∀ d i N, F d i N → E d i N) :
    Priced tr F J := by
  rw [priced_iff] at a ⊢
  intro m
  exact ⟨fun i N p => (a m).1 i N (h m i N p),(a m).2.reduce (h m)⟩

theorem LocalPrices.select (a : LocalPrices tr E J) (t : Holds E T) :
    ∃ b, Priced tr (restrict E b) J ∧ ∀ d i N, restrict E b d i N → T d i N := by
  obtain ⟨r,h⟩ := a.priced
  choose c e using fun m => late_onset (t m)
  refine ⟨fun d => (r d).both (c d),inherit_price h ?_,?_⟩
  · intro m i N p
    exact (((r m).both_keep (c m)).mp p).1
  · intro m i N p
    obtain ⟨y,z,g⟩ := (((r m).both_keep (c m)).mp p).2
    exact e m i N z g y

theorem LocalPrices.unique (a : LocalPrices tr E J) (t : Holds E T) :
    ∃ b, (∀ d i N, restrict E b d i N → T d i N) ∧
      ∀ B, Lift B → ∃! D : Renormalization tr,
        fam D = WeightTurn.combine (switched (restrict E b) J B) ∧ Implements D E J := by
  obtain ⟨r,k,s⟩ := a.select t
  refine ⟨r,s,fun B h => ?_⟩
  obtain ⟨R,e,u⟩ := WeightTurn.build k h
  exact ⟨R,⟨e,implements_of_switch e⟩,fun _ b => u _ b.1⟩

end NativeDelay

#print axioms NativeDelay.inherit_price
#print axioms NativeDelay.LocalPrices.select
#print axioms NativeDelay.LocalPrices.unique
