import D4Bridge.MovingRows

/-! Finite sets of ordinary and moved insertions suffice. Synchronize the Ward identities on a fixed basis before applying them to a scale-dependent field. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {I J E T α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup T] [NormedSpace ℂ T]
    [FiniteDimensional ℂ T] {l : Filter α} {P : Separated I E} {Q : Separated J T}
    (M : MovingProbes P l) (N : MovingProbes Q l)

theorem moving_equal {u v : α → E} {a : I → α → ℂ}
    (hu : ∀ i ∈ probeList P, Tendsto (fun t => a i t - M.read t i (u t)) l (𝓝 0))
    (hv : ∀ i ∈ probeList P, Tendsto (fun t => a i t - M.read t i (v t)) l (𝓝 0)) :
    Tendsto (fun t => u t - v t) l (𝓝 0) :=
  (listedMoving M).unique (a := fun i => a i) (fun i => hu i i.property)
    (fun i => hv i i.property)

theorem moving_ward (q : E →ₗ[ℂ] T) (move : J → I)
    (ward : ∀ j ∈ probeList Q, ∀ k, ∀ᶠ t in l,
      N.read t j (q (Module.finBasis ℂ E k)) = -M.read t (move j) (Module.finBasis ℂ E k)) :
    ∀ᶠ t in l, ∀ j ∈ probeList Q, ∀ x, N.read t j (q x) = -M.read t (move j) x := by
  have h := eventually_all.mpr fun j : probeList Q =>
    eventually_all.mpr (ward j j.property)
  filter_upwards [h] with t ht
  intro j hj x
  have e : (N.read t j).comp q = -M.read t (move j) :=
    (Module.finBasis ℂ E).ext (ht ⟨j,hj⟩)
  exact LinearMap.congr_fun e x

theorem moving_closed (q : E →ₗ[ℂ] T) (move : J → I)
    (ward : ∀ j ∈ probeList Q, ∀ k, ∀ᶠ t in l,
      N.read t j (q (Module.finBasis ℂ E k)) = -M.read t (move j) (Module.finBasis ℂ E k))
    {v : α → E} {a : I → α → ℂ}
    (hr : ∀ j ∈ probeList Q, Tendsto (fun t => a (move j) t -
      M.read t (move j) (v t)) l (𝓝 0))
    (hc : ∀ j ∈ probeList Q, Tendsto (a (move j)) l (𝓝 0)) :
    Tendsto (fun t => q (v t)) l (𝓝 0) := by
  apply listed_zero (M := N)
  intro j hj
  have h := (hr j hj).sub (hc j hj)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [moving_ward M N q move ward] with t ht
  rw [ht j hj]
  abel

#print axioms XuGap.NativeSchwartz.moving_equal
#print axioms XuGap.NativeSchwartz.moving_ward
#print axioms XuGap.NativeSchwartz.moving_closed
end XuGap.NativeSchwartz
