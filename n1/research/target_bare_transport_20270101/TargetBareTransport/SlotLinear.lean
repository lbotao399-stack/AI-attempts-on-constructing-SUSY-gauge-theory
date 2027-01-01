import TargetBareTransport.Physical
import TargetLabelMotion.Slot

/-! At one fixed period torus separation implies separation in space. Thus the already proved cutoff row applies at any position of a mixed word. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
variable {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}

open TargetLabelMotion

theorem disjoint_of_period {V : Type} {w : Word V} {d : ℝ} (h : Separate d w) : Disjoined w := by
  obtain ⟨ε,pos,compact,pairs⟩ := h
  refine ⟨compact,pairs.imp ?_⟩
  intro a b e
  apply Set.disjoint_left.mpr
  intro x hx hy
  have q := e x hx x hy 0
  simp at q
  rw [show (WithLp.toLp 2 fun _ : Fin 4 => (0 : ℝ) : Space) = 0 from rfl,smul_zero,norm_zero] at q
  exact pos.not_ge q

theorem insert {V : Type} {u v : Word V} {d : ℝ} {x : V} {f : Test}
    (h : Separate d (u ++ (x,f) :: v)) (y : V) : Separate d (u ++ (y,f) :: v) := by
  simpa only [Separate,Apart,List.forall_mem_append,List.forall_mem_cons,
    List.pairwise_append,List.pairwise_cons] using h

theorem row_linear (hc : IsCutoff c) (β : ℕ → ℕ → ℝ)
    {m : ℕ} (n : ℕ) {u v : Word X.R} {f : Test} {x : X.R}
    (sep : Separate (p m) (u ++ (x,f) :: v)) :
    ∃ L : X.R →ₗ[ℂ] ℂ, ∀ r, X.value c β m n (u ++ (r,f) :: v) = L r :=
  cutoff_row hc m n ⟨u,f,v,disjoint_of_period (insert sep 0)⟩

theorem slot_sub (hc : IsCutoff c) (β : ℕ → ℕ → ℝ)
    {m : ℕ} (n : ℕ) {u v : Word X.R} {f : Test} {x : X.R} (y : X.R)
    (sep : Separate (p m) (u ++ (x,f) :: v)) :
    X.value c β m n (u ++ (x-y,f) :: v) =
      X.value c β m n (u ++ (x,f) :: v) - X.value c β m n (u ++ (y,f) :: v) := by
  obtain ⟨L,h⟩ := row_linear hc β n sep
  rw [h,h,h,map_sub]

end
end TargetBareTransport

#print axioms TargetBareTransport.disjoint_of_period
#print axioms TargetBareTransport.insert
#print axioms TargetBareTransport.row_linear
#print axioms TargetBareTransport.slot_sub
