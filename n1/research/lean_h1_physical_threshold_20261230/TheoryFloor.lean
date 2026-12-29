import GapOfTheory
import ProbeOutput

/-!
# The Hamiltonian inequality on the original smooth domain

Subtraction takes place in the low band before invoking the bound on
the generator. No essential self-adjointness of a smaller domain is assumed.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

/-- The variational inequality in the definition of MassGap at a specified value. -/
def EnergyFloor (T : Theory) (d : ℝ) : Prop :=
  ∀ v : T.U.smooth, ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 →
    d * ‖(v : T.H)‖ ^ 2 ≤ (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re

theorem floor_of_flat (h : SYM T) (b : Base T) {d : ℝ} (hd : 0 ≤ d)
    (flat : b.J.cut d = b.J.cut 0) : EnergyFloor T d := by
  intro v hv
  apply (Proof.EnergyDense Proof.SymbolBound T.H T.U h.spectrum).2.2.1 d hd v
  intro w hw
  rw [← WardProof.Goal.cut_low b d, flat] at hw
  obtain ⟨u, rfl⟩ := hw
  have ground := (b.J.cut_band 0).idem u
  have vac := h.vacuum_unique (b.J.cut 0 u) (fun x => by
    rw [← b.trans x]
    exact b.J.fixed_of_ground ground _)
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp vac
  change ⟪b.J.cut 0 u, (v : T.H)⟫_ℂ = 0
  rw [← hz, inner_smul_left, hv, mul_zero]

theorem flat_below_floor (h : SYM T) (M : Model T) {e d : ℝ}
    (he : 0 ≤ e) (hed : e < d) (lower : EnergyFloor T d) :
    M.J.cut e = M.J.cut 0 := by
  have g : M.J.cut 0 (T.Ω : T.H) = T.Ω := by rw [← M.vacuum]; exact M.Z.ground
  have low := Proof.LowEnergy Proof.SymbolBound T.H T.U h.spectrum e he
  ext x
  let v := M.J.cut e x
  let z := ⟪(T.Ω : T.H), v⟫_ℂ
  let w := v - z • (T.Ω : T.H)
  have band : w ∈ T.U.low e := by
    rw [← WardProof.Goal.cut_low M.toBase e]
    refine ⟨w, ?_⟩
    change M.J.cut e w = w
    dsimp only [w, v]
    rw [map_sub, map_smul, (M.J.cut_band e).idem x, M.J.cut_ground g he]
  have perp : ⟪(T.Ω : T.H), w⟫_ℂ = 0 := by
    dsimp only [w, z]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h.vacuum_norm]
    simp
  let u : T.U.smooth := ⟨w, low.2.1 band⟩
  have le : d * ‖w‖ ^ 2 ≤ e * ‖w‖ ^ 2 := calc
    _ ≤ (⟪w, (T.U.P 0 u : T.H)⟫_ℂ).re := lower u perp
    _ ≤ ‖⟪w, (T.U.P 0 u : T.H)⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖w‖ * ‖(T.U.P 0 u : T.H)‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (e * ‖w‖) :=
      mul_le_mul_of_nonneg_left (low.2.2.2 0 u band).2 (norm_nonneg _)
    _ = _ := by ring
  have zero : w = 0 := by
    by_contra hw
    exact (not_lt_of_ge le) (mul_lt_mul_of_pos_right hed (pow_pos (norm_pos_iff.mpr hw) _))
  have eq : M.J.cut e x = z • (T.Ω : T.H) := sub_eq_zero.mp zero
  have n := congrArg (fun A : T.H →L[ℂ] T.H => A x) (M.J.nested he)
  change (M.J.cut 0 * M.J.cut e) x = M.J.cut 0 x at n
  rw [ContinuousLinearMap.mul_apply, eq, map_smul, g] at n
  exact eq.trans n

#print axioms GoT.Physical.EnergyFloor
#print axioms GoT.Physical.floor_of_flat
#print axioms GoT.Physical.flat_below_floor
end GoT.Physical
