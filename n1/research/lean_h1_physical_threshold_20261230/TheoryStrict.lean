import TheoryBand
import TheoryTail
import TheoryTrial

/-!
# The variational infimum is never a minimum

The extremal mass is a valid lower bound even though no nonzero
smooth excitation has this expectation per squared norm.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem strict_floor (h : SYM T) (M : Model T) (v : T.U.smooth)
    (hv : ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0) (nz : (v : T.H) ≠ 0) :
    edge M * ‖(v : T.H)‖^2 < (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re := by
  by_contra! le
  have fixed : M.J.cut (edge M) v = v := by
    apply M.J.cut_right
    intro d hd
    have a := (tail_estimate h M hd.le v hv).trans (sub_nonpos.mpr le)
    by_contra neq
    exact not_lt_of_ge a (mul_pos (sub_pos.mpr hd)
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm neq))) _))
  rw [edge, (probe h M).2.1] at fixed
  have a := vacuum_perp h M.toBase hv v
  rw [fixed] at a
  exact nz ((inner_self_eq_zero (𝕜 := ℂ)).mp a)

def energies (T : Theory) : Set ℝ :=
  {d | ∃ v : T.U.smooth, ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 ∧ ‖(v : T.H)‖ = 1 ∧
    (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re = d}

theorem open_floor (h : SYM T) (M : Model T) :
    IsGLB (energies T) (edge M) ∧ edge M ∉ energies T := by
  have strict : ∀ a ∈ energies T, edge M < a := by
    rintro a ⟨v, hv, unit, rfl⟩
    have nz : (v : T.H) ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
    simpa only [unit, one_pow, mul_one] using strict_floor h M v hv nz
  refine ⟨⟨fun a ha => (strict a ha).le, ?_⟩, fun bad => lt_irrefl _ (strict _ bad)⟩
  intro d bound
  by_contra! hd
  obtain ⟨v, hv, u, low⟩ := trial h M hd
  exact not_lt.mpr (bound (show _ ∈ energies T from ⟨v,hv,u,rfl⟩)) low

#print axioms GoT.Physical.strict_floor
#print axioms GoT.Physical.energies
#print axioms GoT.Physical.open_floor
end GoT.Physical
