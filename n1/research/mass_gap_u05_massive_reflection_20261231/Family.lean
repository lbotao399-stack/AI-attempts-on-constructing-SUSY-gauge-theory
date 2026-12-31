import MassBridge.Separated

/-! Diagonal argument of XuGap.CommonOS.family with the compact separated cover. Sampling precedes all estimates. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
open XuGap.CommonOS
variable {f g : Fin k → Test}

theorem patch_family {J : Type} [Countable J] (k : J → ℕ) (X : ∀ j, ℕ → Tests (k j) → ℂ) :
    ∃ c : ℕ → ℕ, StrictMono c ∧
    ∀ j (p : CoverCode (k j)), Control (region p) (X j) →
      (∀ᶠ n in atTop, SubSlot (region p) (X j n)) →
      ∀ f, Fits (region p) f → Settles (fun n => X j (c n) f) := by
  classical
  choose u hu using fun j (p : CoverCode (k j)) i => sample (region p i) (region_compact p i)
  let I := Σ j, CoverCode (k j) × (Fin (k j) → ℕ)
  let Y := fun n (t : I) => X t.1 n (fun i => u t.1 t.2.1 i (t.2.2 i))
  obtain ⟨c,hc,h⟩ := diagonal Y
  refine ⟨c,hc,fun j p hb hs => ?_⟩
  obtain ⟨C,s,he⟩ := hb
  refine all_slots (region p) (fun n => X j (c n))
    ⟨C,s,hc.tendsto_atTop.eventually he⟩ (hc.tendsto_atTop.eventually hs)
    (u j p) (hu j p) (fun a => h ⟨j,p,a⟩ ?_)
  refine ⟨C * ∏ i, size s (u j p i (a i)),?_⟩
  filter_upwards [he] with n hn
  exact hn _ (fun i => (hu j p i).1 (a i))

#print axioms MassBridge.patch_family

end MassBridge
end
