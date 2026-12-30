import SignedRows.LayerMass
import GroupedPaths.TableLimit

/-! Recovery of the numerical polynomial as an unconditional sum over all length classes. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualWickTablePolynomial851
variable {Ω Y : Type} [Fintype Y] [LinearOrder Y] {n : ℕ} {α s b h : ℝ}
  (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n))
  (x : Ω) (τ : Fin n → ℕ)

open Filter Topology

theorem layer_exact (ha : 0 ≤ α) (c : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (y : Finset Y) :
    HasSum (fun τ => layerTable A C x τ y)
      (actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
        (A.read x) (C.read x) (List.finRange n) y) := by
  let a := fun u : Finset ℕ => fun i y => ∑ k ∈ u, layerOpen A x i y k
  let d := fun u : Finset ℕ => fun i j => ∑ k ∈ u, layerPair C x i j k
  have hA : Tendsto a atTop (𝓝 (A.read x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => layer_sum (A.get i j) ha x
  have hC : Tendsto d atTop (𝓝 (C.read x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => layer_sum (C.get i j) ha x
  have ht := table_tendsto a d hA hC y
  have w := layer_summable A C x ha c y
  refine (show (∑' τ, layerTable A C x τ y) =
    actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
      (A.read x) (C.read x) (List.finRange n) y from ?_) ▸ w.hasSum
  have hw : Tendsto (fun t : Finset (Fin n → ℕ) => ∑ τ ∈ t, layerTable A C x τ y)
      atTop (𝓝 (∑' τ, layerTable A C x τ y)) := w.hasSum
  refine tendsto_nhds_unique (hw.comp (box_limit n)) (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop ({0} : Finset ℕ)] with u hu
  exact (finite_classes _ (layerOpen A x) (layerPair C x) u
    ⟨0, hu (Finset.mem_singleton_self _)⟩ y).symm

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.layer_exact
