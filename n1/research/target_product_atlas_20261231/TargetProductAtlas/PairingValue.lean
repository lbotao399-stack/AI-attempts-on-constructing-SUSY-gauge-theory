import TargetProductAtlas.OuterIntegral

/-! Define the pairing by the two successive limits without choosing local extensions. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

variable {g : ℕ → ℕ} {f : TestSpace (Sites k)}

def innerValue (A : ArrayForm (Sites k)) (f : TestSpace (Sites k)) (m : ℕ) :=
  capLimit (fun n => A m n f)

def pairingValue (A : ArrayForm (Sites k)) (g : ℕ → ℕ) (f : TestSpace (Sites k)) :=
  capLimit (fun m => innerValue A f (g m))

theorem HasPairing.inner (h : HasPairing A g f) :
    ∀ᶠ m in atTop, Tendsto (fun n => A m n f) atTop (𝓝 (innerValue A f m)) := by
  obtain ⟨S,_,hi,_⟩ := h
  exact hi.mono fun _ hm => tendsto_nhds_limUnder ⟨_,hm⟩

theorem HasPairing.outer (h : HasPairing A g f) (hg : StrictMono g) :
    Tendsto (fun m => innerValue A f (g m)) atTop (𝓝 (pairingValue A g f)) := by
  obtain ⟨S,z,hi,ho⟩ := h
  exact tendsto_nhds_limUnder ⟨z,ho.congr'
    ((hg.tendsto_atTop.eventually hi).mono fun m hm => hm.limUnder_eq.symm)⟩

theorem HasPairing.bound (h : HasPairing A g f) (hg : StrictMono g) {L : ℝ}
    (hb : ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖A m n f‖ ≤ L) :
    ‖pairingValue A g f‖ ≤ L := by
  apply le_of_tendsto (h.outer hg).norm
  filter_upwards [hg.tendsto_atTop.eventually h.inner,hg.tendsto_atTop.eventually hb] with m hm hn
  exact le_of_tendsto hm.norm hn

end
end TargetReconstruction.UniformOrder
