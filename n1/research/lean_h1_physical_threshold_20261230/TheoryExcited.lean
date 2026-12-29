import GapOfTheory
import ProbeOutput

/-!
# The reduced energy step is nonzero

A flat spectrum on the entire Hilbert space would put every vector
on the vacuum line. Even one nonzero variation rules this out.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem excited (h : SYM T) (b : Base T) : 0 < ‖b.J.buffer - b.J.cut 0‖ := by
  apply norm_pos_iff.mpr
  intro zero
  have flat (n : ℕ) : b.J.cut n = b.J.cut 0 := by
    apply b.J.flat_cut_of_buffer (by positivity)
    rw [zero, norm_zero]
    exact Real.exp_pos _
  have all (v : T.H) : b.J.cut 0 v = v := by
    have t := b.J.cut_tendsto v
    simp_rw [flat] at t
    exact tendsto_nhds_unique tendsto_const_nhds t
  have vac (v : T.U.smooth) : (v : T.H) ∈ Submodule.span ℂ {(T.Ω : T.H)} := by
    apply h.vacuum_unique
    intro x
    rw [← b.trans x]
    exact b.J.fixed_of_ground (all _) _
  have zq : T.Q 0 = 0 := by
    apply LinearMap.ext
    intro v
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (vac v)
    have eq : v = z • T.Ω := Subtype.ext hz.symm
    rw [eq, map_smul, (h.charge_vacuum 0).1, smul_zero]
    rfl
  have zd : T.δ 0 (T.lam 1) = 0 := by
    apply h.field_injective
    intro f _
    rw [← (h.variation 0 (T.lam 1) f).1, zq, zero_mul, mul_zero, sub_zero]
  exact h.F_ne (by rw [GoT.Theory.F, zd, smul_zero])

#print axioms GoT.Physical.excited
end GoT.Physical
