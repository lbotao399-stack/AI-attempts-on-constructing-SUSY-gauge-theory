import ShcTests

/-!
# Realizing projected subspaces in the original labels
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel

variable {T : Theory} {F : Frame freeM T} {N : ℕ} {σ : ℕ → ℕ}

theorem unpack {K : Submodule ℂ T.L} {x : ℕ → freeM.X N} {v : freeM.X N}
    (a : ∀ i, x i ∈ part F N K (σ i)) (t : Tendsto x atTop (𝓝 v)) :
    ∃ w : ℕ → T.L, (∀ i, w i ∈ K) ∧ F.To N σ w v := by
  choose y h e using a
  refine ⟨fun i => (y i).val,h,y,fun i => rfl,?_⟩
  have z : (fun i => F.J N (σ i) (y i)) = x := funext e
  rw [z]
  exact t

theorem pack {K : Submodule ℂ T.L} {w : ℕ → T.L} {v : freeM.X N}
    (h : F.To N σ w v) (a : ∀ i, w i ∈ K) :
    ∃ x : ℕ → freeM.X N, (∀ i, x i ∈ part F N K (σ i)) ∧ Tendsto x atTop (𝓝 v) := by
  obtain ⟨y,d,t⟩ := h
  refine ⟨fun i => F.J N (σ i) (y i),fun i => ⟨y i,?_,rfl⟩,t⟩
  change (y i).val ∈ K
  rw [d]
  exact a i

#print axioms FrameRotation.unpack
#print axioms FrameRotation.pack
end FrameRotation
