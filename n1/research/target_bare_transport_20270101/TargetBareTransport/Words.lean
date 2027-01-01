import TargetBareTransport.Labels

/-! A change of raw coordinates keeps the list, the test functions and every separation margin. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}

def words {V W : Type} (f : V → W) (w : Word V) : Word W :=
  w.map fun e => (f e.1,e.2)

theorem append {V W : Type} (f : V → W) (u v : Word V) :
    words f (u ++ v) = words f u ++ words f v := List.map_append

theorem undo (h : IsBare X mix ι) (k : IsBare Y mix κ) (w : Word X.R) :
    words (relabel k h) (words (relabel h k) w) = w := by
  simp [words,List.map_map,Function.comp_def,inverse]

variable {V W : Type} {d ε : ℝ} {w : Word V}

theorem apart (f : V → W) : Apart d ε (words f w) ↔ Apart d ε w := by
  simp only [Apart,words,List.pairwise_map,List.forall_mem_map]

theorem separate (f : V → W) : Separate d (words f w) ↔ Separate d w := by
  simp only [Separate,apart]

theorem disjoined (f : V → W) : Disjoined (words f w) ↔ Disjoined w := by
  simp only [Disjoined,words,List.pairwise_map,List.forall_mem_map]

theorem half (f : V → W) : InHalf d (words f w) ↔ InHalf d w := by
  simp only [InHalf,words,List.forall_mem_map]

end
end TargetBareTransport

#print axioms TargetBareTransport.words
#print axioms TargetBareTransport.append
#print axioms TargetBareTransport.undo
#print axioms TargetBareTransport.apart
#print axioms TargetBareTransport.separate
#print axioms TargetBareTransport.disjoined
#print axioms TargetBareTransport.half
