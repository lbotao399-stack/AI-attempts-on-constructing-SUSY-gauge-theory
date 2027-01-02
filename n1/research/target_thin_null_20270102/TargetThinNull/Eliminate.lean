import TargetThinNull.Test
import TargetThinNull.Stability
import TargetThinNull.Number

/-! The moving test implies exact scalar factorization for the original limiting functional. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

theorem inheritance {A : Type} {l : ℕ} {D : Fin l → SumOf A}
    {b : Fin l → ℂ} {q : Word A}
    (h : ∀ t ∈ combination b D, Disjoined (t.2 ++ q)) (j : Fin l) :
    ∀ t ∈ D j, Disjoined (t.2 ++ q) := by
  intro t ht
  exact h (b j * t.1,t.2)
    (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_map.mpr ⟨t,ht,rfl⟩⟩)

theorem eliminate (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    {l : ℕ} {D : Fin l → SumOf X.R} {b : Fin l → ℂ} {q : Word X.R}
    (d : Disjoined q) (a : ∀ t ∈ combination b D, Disjoined (t.2 ++ q))
    (h : trial X c β φ ψ D b q) :
    applySum W₀ (extend (combination b D) q) = applySum W₀ (combination b D) * W₀ q := by
  apply sub_eq_zero.mp
  rw [← connected,linear]
  exact stability (F := fun k j => connected (readout X c β φ ψ k) (D j) q)
    (fun j => subtract hS hW grow d (inheritance a j))
    (selected hS hW grow d) (fun _ ε => as_frequent hc h ε)

end
end TargetThinNull

#print axioms TargetThinNull.inheritance
#print axioms TargetThinNull.eliminate
