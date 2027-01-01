import NativeWindow.Preserved

/-! A common early segment may be dropped for any finite family of words. Subsequences in the period and cutoff remain independent. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}
open LatticeDag.Xi

def Later (A B : ℕ → ℕ → ℂ) := ∀ᶠ i in atTop, ∀ N, A i N = B i N

variable {F H : ℕ → ℕ → ℂ} {b : ℂ}

theorem Later.backwards (a : Later F H) : Later H F :=
  a.mono fun _ e N => (e N).symm

theorem Later.sub (a : Later F H) (c : ℂ) :
    Later (fun i N => F i N - c) (fun i N => H i N - c) :=
  a.mono fun _ e N => congrArg (fun z => z - c) (e N)

theorem Later.tiny (a : Later F H) (h : Tiny F) : Tiny H := by
  intro ε b
  filter_upwards [a,h ε b] with i e w
  filter_upwards [w] with N t
  rw [← e]
  exact t

theorem Later.limit (a : Later F H) (h : IterLim F b) : IterLim H b := by
  obtain ⟨l,w,c⟩ := h
  refine ⟨l,?_,c⟩
  filter_upwards [w,a] with i t e
  exact t.congr' (Eventually.of_forall e)

theorem Later.list {α : Type*} (d : List α) {A B : α → ℕ → ℕ → ℂ}
    (h : ∀ j, Later (A j) (B j)) :
    Later (fun i N => (d.map fun j => A j i N).sum)
      (fun i N => (d.map fun j => B j i N).sum) := by
  have k : ∀ᶠ i in atTop, ∀ j ∈ d, ∀ N, A j i N = B j i N :=
    (eventually_all_finite (List.finite_toSet d)).mpr fun j _ => h j
  filter_upwards [k] with i t
  intro N
  exact congrArg List.sum (List.map_congr_left fun j e => t j e N)

end NativeStages

#print axioms NativeStages.Later.backwards
#print axioms NativeStages.Later.sub
#print axioms NativeStages.Later.tiny
#print axioms NativeStages.Later.limit
#print axioms NativeStages.Later.list
