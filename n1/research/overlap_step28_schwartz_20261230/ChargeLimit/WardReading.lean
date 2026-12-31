import ChargeLimit.WardBoundary

/-! A scalar functional of the ordered table using only its
divergence tests. Nonzero responses can also be reconstructed. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
variable (C : Coefficients) (α : Fin 4) (l : Fin k → Paper.Field) (u : Input (k+1))

def nodes (D : Data) (m n : ℕ) :=
  chart (u.scale m) (node n) * (u.phase / factor l) *
    divergenceTest D (wickRows C) α l (u.probe m n)

def height (D : Data) (m : ℕ) :=
  read (nodes C α l u D m) (endpoint (u.scale m))

def evaluate (D : Data) :=
  limUnder atTop (height C α l u D)

theorem recover_height (W : IsWightman T) (m : ℕ) :
    Recovers (nodes C α l u (sector T) m) (endpoint (u.scale m))
      (∑ μ, ∑ b, C μ α b * shiftedTerm T (append l b) u (Fin.last k) μ m) := by
  have hp : 0 < u.scale m := speed_pos (node_pos m) u.size.nonneg
  rw [← response_endpoint,show nodes C α l u (sector T) m =
      fun n => diskResponse C α l u T m (node n) from
        funext fun n => (response_node C α l u T m n).symm]
  exact disk_read (response_holomorphic C α l u W m) (endpoint_lt hp)

theorem height_limit (W : IsWightman T) :
    Tendsto (height C α l u (sector T)) atTop
      (𝓝 (∑ μ, ∑ b, C μ α b * insertion W (append l b) u (Fin.last k) μ)) := by
  have he : height C α l u (sector T) = fun m =>
      ∑ μ, ∑ b, C μ α b * shiftedTerm T (append l b) u (Fin.last k) μ m :=
    funext fun m => (recover_height C α l u W m).eq
  rw [he]
  exact tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun b _ =>
    (insertion_limit W _ u _ μ).const_mul _

theorem evaluated (W : IsWightman T) :
    evaluate C α l u (sector T) =
      ∑ μ, ∑ b, C μ α b * insertion W (append l b) u (Fin.last k) μ :=
  (height_limit C α l u W).limUnder_eq

end ChargeLimit.LatticeWard
