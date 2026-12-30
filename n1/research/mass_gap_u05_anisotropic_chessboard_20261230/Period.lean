import StripBound.Pattern

/-! Final period padding and the continuum chessboard estimate for fixed words. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
variable {n : ℕ} {Y : ℝ}
variable {s κ : ℝ} {G K : ℕ} {p : Mark} {A' : Finset Label}
variable {P : Budget D A} {R : Renormalization tr} {z₀ : MassLift.Scalar}
theorem Width.covers (p : Width h d ℓ H) (g : 2*n*ℓ ≤ d) : n ≤ H := by
  have h : (n : ℝ) ≤ H := by
    rw [p.side] at g
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right g p.pos) (by norm_num)
  exact_mod_cast h

theorem Pattern.readings (g : Pattern D ℓ (-(n*ℓ)) (2*n) w Y)
    (e : Inputs R z₀ D) (a : Admissible D ℓ) :
    ∀ᶠ i in atTop, ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → RawCharge D i 𝒰 w Y := by
  obtain ⟨A,κ,f,hκ,r⟩ := g
  obtain ⟨P⟩ := budget e f
  filter_upwards [a.2,r,P.late,tr.side_lim.eventually (eventually_ge_atTop (2*n*ℓ))]
    with i w₀ z p side 𝒰 hu
  obtain ⟨H,q⟩ := w₀
  obtain ⟨b,_,rules⟩ := p 𝒰 hu
  let b₀ : Board D A ℓ i 𝒰 := ⟨H,q,κ,hκ,b,rules⟩
  have hi := z 𝒰 hu A (Finset.Subset.refl _) b₀ le_rfl (by linarith)
    (by push_cast;linarith)
  exact hi.pad (q.covers side)

theorem Pattern.estimate (g : Pattern D ℓ (-(n*ℓ)) (2*n) w Y)
    (e : Inputs R z₀ D) (a : Admissible D ℓ) (σ : Selection R) (hw : Ordered w) :
    ‖val σ.S w‖ ≤ Y :=
  selection_bound e.toLeaves σ hw (g.readings e a)

#print axioms StripBound.Width.covers
#print axioms StripBound.Pattern.readings
#print axioms StripBound.Pattern.estimate

end StripBound
end
