import TheoryOptimal

/-!
# Excess energy controls the entire upper tail

Low-band preservation of the Hamiltonian and symmetry on smooth
vectors are sufficient to split the two quadratic forms.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem perp_tail (b : Base T) (v : T.H) (d : ℝ) (w : T.H) (hw : w ∈ T.U.low d) :
    ⟪w, v - b.J.cut d v⟫_ℂ = 0 := by
  rw [← WardProof.Goal.cut_low b d] at hw
  obtain ⟨x, rfl⟩ := hw
  change ⟪b.J.cut d x, v - b.J.cut d v⟫_ℂ = 0
  rw [(b.J.cut_band d).hermitian, map_sub, (b.J.cut_band d).idem, sub_self, inner_zero_right]

theorem tail_estimate (h : SYM T) (M : Model T) {d : ℝ} (hd : edge M ≤ d)
    (v : T.U.smooth) (hv : ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0) :
    (d - edge M) * ‖(v : T.H) - M.J.cut d v‖^2 ≤
      (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re - edge M * ‖(v : T.H)‖^2 := by
  have d0 := (edge_pos h M).le.trans hd
  have low := Proof.LowEnergy Proof.SymbolBound T.H T.U h.spectrum d d0
  have en := Proof.EnergyDense Proof.SymbolBound T.H T.U h.spectrum
  have cut : M.J.cut d v ∈ T.U.low d := by
    rw [← WardProof.Goal.cut_low M.toBase d]
    exact ⟨v, rfl⟩
  let u : T.U.smooth := ⟨M.J.cut d v, low.2.1 cut⟩
  let w := v - u
  have decomp : u + w = v := add_sub_cancel _ _
  have perp : ∀ z ∈ T.U.low d, ⟪z, (w : T.H)⟫_ℂ = 0 :=
    perp_tail M.toBase v d
  have uq : ⟪(T.Ω : T.H), (u : T.H)⟫_ℂ = 0 := by
    have g : M.J.cut 0 (T.Ω : T.H) = T.Ω := by rw [← M.vacuum]; exact M.Z.ground
    change ⟪(T.Ω : T.H), M.J.cut d v⟫_ℂ = 0
    rw [← (M.J.cut_band d).hermitian, M.J.cut_ground g d0, hv]
  have uw := perp u cut
  have hp := perp (T.U.P 0 u) (low.2.2.2 0 u cut).1
  have uw' : ⟪(u : T.H), (T.U.P 0 w : T.H)⟫_ℂ = 0 :=
    (en.1 0 w u).trans hp
  have wu' : ⟪(w : T.H), (T.U.P 0 u : T.H)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hp, map_zero]
  have split : (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re =
      (⟪(u : T.H), (T.U.P 0 u : T.H)⟫_ℂ).re + (⟪(w : T.H), (T.U.P 0 w : T.H)⟫_ℂ).re := by
    rw [← decomp, map_add, Submodule.coe_add, Submodule.coe_add,
        inner_add_left, inner_add_right, inner_add_right, uw', wu', add_zero, zero_add, Complex.add_re]
  have ns : ‖(v : T.H)‖^2 = ‖(u : T.H)‖^2 + ‖(w : T.H)‖^2 := by
    rw [← decomp, Submodule.coe_add]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ uw
  change (d - edge M) * ‖(w : T.H)‖^2 ≤ _
  rw [split, ns]
  nlinarith only [(best_floor h M).1 u uq, en.2.2.1 d d0 w perp]

#print axioms GoT.Physical.perp_tail
#print axioms GoT.Physical.tail_estimate
end GoT.Physical
