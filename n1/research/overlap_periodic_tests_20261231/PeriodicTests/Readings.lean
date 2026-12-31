import PeriodicTests.Scale
import PeriodicTests.Jets

/-! A separate bound for each actual P word gives the two orders used in extraction and translation. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open FixedWords LatticeDag.Xi LatticeDag.Compact

variable {P : Programme}

/-- One real constant after the labelled word and all tests have been fixed.
Both starting indices can depend on this word. The inner one may also depend on i. -/
def Pointwise (X : Auxiliary P) : Prop :=
  ∀ l : Word Label, SepP X.d (tests l) → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.corr i N l‖ ≤ C

variable {X : Auxiliary P}

theorem on_box (h : Pointwise X) {k : ℕ} (V : Fin k → Label) {K : Fin k → Set E4} (hK : ∀ j, IsCompact (K j))
    (hS : ∀ f : Fin k → Test, InBox K f → SepP X.d (List.ofFn f)) :
    Windows (famP X) V K := by
  let D := fun j => supp (K j)
  have eqv (j : Fin k) (f : Test) := supp_iff (hK j).isClosed f
  have b : BoundedReadings D (fun i N => (multiP X).map i N V) := by
    intro f hf
    refine h (List.ofFn fun j => (V j, f j)) ?_
    rw [tests, List.map_ofFn]
    exact hS f fun j => (eqv j _).mp (hf j)
  obtain ⟨A, s, hA, hi⟩ := two_orders D _ (fun j => supp_closed _) (fun i N => corr_continuous X i N V) b
  refine ⟨A, s, hA, ?_⟩
  filter_upwards [hi] with i h
  obtain ⟨first, C, t, hC, second⟩ := h
  exact ⟨fun f hf => first f (fun j => (eqv j _).mpr (hf j)), C, t, hC, second.mono
    fun _ hN f hf => hN f (fun j => (eqv j _).mpr (hf j))⟩

theorem separated_windows (h : Pointwise X) {k : ℕ} (V : Fin k → Label) {K : Fin k → Set E4}
    (hK : ∀ j, IsCompact (K j)) (hO : ∀ j, K j ⊆ cube X.d)
    (hW : ∀ i j, i < j → K i ×ˢ K j ⊆ {p : E4 × E4 | Apart X.d p.1 p.2}) :
    Windows (famP X) V K :=
  on_box h V hK fun f hf => (sepP_ofFn f).2 ⟨fun j => (hK j).of_isClosed_subset (isClosed_tsupport _) (hf j),
    fun j => (hf j).trans (hO j), fun i j l => (Set.prod_mono (hf i) (hf j)).trans (hW i j l)⟩

end PeriodicTests

#print axioms PeriodicTests.on_box
#print axioms PeriodicTests.separated_windows
