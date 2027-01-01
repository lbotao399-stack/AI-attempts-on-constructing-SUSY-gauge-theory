import SectorGap.Wick
import SectorGap.ChargeTest
import SectorGap.StressBand

/-!
# A gapped SYM sector cannot obey the centered Wick formula of order four

The gap is an input here. In the selected-sector proof it is obtained
first from the normalized continuum packet, independently of nonfreeness.
-/

noncomputable section

open scoped InnerProductSpace
open GoT LatticeGap

namespace SectorGap

variable {T : Theory} {m : ℝ}

theorem proportional (h : SYM T) (gap : PhysicalGap T m) {v : T.U.smooth}
    (e : T.U.P 0 v = 0) : v = ⟪(T.Ω : T.H),(v : T.H)⟫_ℂ • T.Ω := by
  let c := ⟪(T.Ω : T.H),(v : T.H)⟫_ℂ
  let u := v - c • T.Ω
  have z : T.U.P 0 u = 0 := by
    unfold u
    rw [map_sub,map_smul,gap.ground,e,smul_zero,sub_zero]
  have p : ⟪(T.Ω : T.H),(u : T.H)⟫_ℂ = 0 := by
    unfold u
    rw [Submodule.coe_sub,Submodule.coe_smul,inner_sub_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,h.vacuum_norm]
    simp [c]
  have a := gap.form u p
  rw [z,Submodule.coe_zero,inner_zero_right,Complex.zero_re] at a
  apply sub_eq_zero.mp
  change u = 0
  by_contra ne
  have pos := norm_pos_iff.mpr (show (u : T.H) ≠ 0 from fun k => ne (Subtype.ext k))
  exact (not_lt.mpr a) (mul_pos gap.positive (pow_pos pos _))

theorem detects (h : SYM T) : ∃ f : Test, HasCompactSupport f ∧
    T.Q 0 (T.field (T.lam 1) f T.Ω) ≠ 0 := by
  by_contra! no
  have odd : T.par (T.lam 1) = -T.lam 1 := by
    rw [Theory.lam,par_δ h,show T.par T.φ = T.φ from (h.φ_scalar _).1]
  have even : T.par (T.δ 0 (T.lam 1)) = T.δ 0 (T.lam 1) := by
    rw [par_δ h,odd,map_neg,neg_neg]
  have z : T.δ 0 (T.lam 1) = 0 := by
    apply h.field_injective
    intro f k
    apply Local.separating h (adj_field h _ _) (Local.remote_field h _ even _ k)
    rw [← (h.variation 0 (T.lam 1) f).1,LinearMap.sub_apply,Module.End.mul_apply,
      Module.End.mul_apply,no f k,(h.charge_vacuum 0).1,map_zero,sub_zero]
  exact h.F_ne (by rw [Theory.F,z,smul_zero])

theorem no_silent_stress (h : SYM T) (gap : PhysicalGap T m) :
    ¬ Frequency.Silent (T := T) (T.momentumDensity 0) (Frequency.punctured m) := by
  intro q
  obtain ⟨f,k,n⟩ := detects h
  have v : T.U.P 0 (T.field (T.lam 1) f T.Ω) = 0 := by
    change (T.U.P 0 * T.field (T.lam 1) f) T.Ω = 0
    rw [Windows.commutes h gap.positive q _ k,Module.End.mul_apply,gap.ground,map_zero]
  exact n (by rw [proportional h gap v,map_smul,(h.charge_vacuum 0).1,smul_zero])

theorem not_gauss (h : SYM T) (gap : PhysicalGap T m) : ¬ GaussFour T := by
  intro ga
  exact no_silent_stress h gap (Frequency.energy_silent h gap.spectrum (Local.ccr h ga))

theorem obstruction (h : SYM T) (gap : MassGap T) : ¬ GaussFour T := by
  obtain ⟨_,g⟩ := physical_gap_of_massGap h.spectrum h.vacuum_trans h.vacuum_norm gap
  exact not_gauss h g

end SectorGap

#print axioms SectorGap.no_silent_stress
#print axioms SectorGap.not_gauss
#print axioms SectorGap.obstruction
