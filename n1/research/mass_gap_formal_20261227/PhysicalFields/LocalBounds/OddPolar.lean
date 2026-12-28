import LocalBounds.ReadOrder

/-!
# Resolving both ordered dotted slots, including the trace

The six null polarizations determine only the symmetric slots.
The missing skew part is the undotted variation of the anomaly.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H


local notation "N₀" => UniformGradient.north
local notation "N₁" => UniformGradient.south

theorem Compose.dotted_order (B : Submodule ℂ V) (A : Z →ₗ[ℂ] Z →ₗ[ℂ] V)
    (h : ∀ z, A z z ∈ B) (hk : A N₁ N₀ - A N₀ N₁ ∈ B) (z y : Z) : A z y ∈ B := by
  have hp : A N₁ N₀ + A N₀ N₁ ∈ B := by
    convert B.sub_mem (B.sub_mem (h (N₀+N₁)) (h N₀)) (h N₁) using 1
    simp only [map_add,LinearMap.add_apply]
    module
  have ha : A N₁ N₀ ∈ B := by
    apply (B.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp
    convert B.add_mem hp hk using 1
    module
  have hb : A N₀ N₁ ∈ B := by
    convert B.sub_mem hp ha using 1
    abel
  have det01 : det N₀ N₁ ≠ 0 := by simp [det,UniformGradient.north,south]
  obtain ⟨a,b,rfl⟩ := basis_span det01 z
  obtain ⟨c,d,rfl⟩ := basis_span det01 y
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  exact B.add_mem (B.smul_mem c (B.add_mem (B.smul_mem a (h N₀)) (B.smul_mem b ha)))
    (B.smul_mem d (B.add_mem (B.smul_mem a hb) (B.smul_mem b (h N₁))))

theorem Compose.odd_skew (M : PointMultiplet q.physical V τ) (i : Fin 2) :
    odd M (UniformGradient.pole i) N₁ N₀ - odd M (UniformGradient.pole i) N₀ N₁ =
      (-1 / (2*M.cX)) • M.Q i M.X := by
  rw [← M.anomaly_eq]
  fin_cases i <;> simp [odd,lin,UniformGradient.north,south,UniformGradient.pole,smul_sub]

theorem Compose.offset_order (M : PointMultiplet q.physical V τ)
    (B : Submodule ℂ V) (hs : ∀ u z, odd M u z z ∈ B)
    (hk : ∀ i, M.Q i M.X ∈ B) (z : Z) (x : Spacetime) :
    offsetVector M z x ∈ B := by
  have h (i : Fin 2) (y : Z) : odd M (UniformGradient.pole i) z y ∈ B := by
    apply dotted_order B _ (hs _)
    rw [odd_skew]
    exact B.smul_mem _ (hk i)
  exact B.add_mem (h 0 (firstRow x)) (h 1 (secondRow x))

#print axioms XuGap.Compose.dotted_order
#print axioms XuGap.Compose.odd_skew
#print axioms XuGap.Compose.offset_order
end XuGap
