import BoundaryWords.MoveWindow

/-! Each fixed pair of offsets of the same parity agrees eventually. The threshold may depend on the offset, and the proof never takes a uniform limit in it. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}
variable {M : ℕ → ℝ} {D : Notes tr} {z : Constants}
variable {K : Label → ℕ} {V : Label} {w p q : Word}
variable {A B L : SeriesWord} {u : ShiftedMark} {b e : ℕ}
variable {δ : ℝ}

def Alternating (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ j, ∀ᶠ N in atTop, F N (j+2) = F N j

theorem same_parity (p : NumberData D z) (μ : Fin 4) (hd : 0 < δ)
    (h : Inside tr i δ w) : Alternating (readingAt D i μ (original w)) := by
  intro j
  filter_upwards [moved_boxes μ hd h j,moved_boxes μ hd h (j+2)] with N a b
  let v := PairedWords.delta tr μ N
  let d : Fin 4 → ℤ := fun ν => if μ = ν+1 then -1 else 0
  have f (q : Mark) (hq : q ∈ shiftList (j • v) w) : InBox tr i q.2 := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    exact a c hc
  have g (q : Mark) (hq : q ∈ shiftList (j • v) w) :
      InBox tr i (shiftT (latticeVec tr N d) q.2) := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    change InBox tr i (shiftT (latticeVec tr N d) (shiftT (j • v) c.2))
    rw [show latticeVec tr N d = 2 • v from twice_delta tr μ N,shift_step]
    exact b c hc
  have e := integer_step p i N d _ f g
  rw [show latticeVec tr N d = 2 • v from twice_delta tr μ N,twice_word] at e
  simp only [readingAt,shifted_original]
  exact e

#print axioms BoundaryWords.Alternating
#print axioms BoundaryWords.same_parity

end BoundaryWords
end
