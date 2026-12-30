import HtData
import ChVBorel

/-! A unique free vacuum identifies the zero-momentum mass. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues MixedVacuum
namespace SectorHeat
variable {T : Theory}

theorem atom_fixed (B : T.U.BorelCalculus) (Y : T.H) {d : E4 → ℂ}
    (h : BddSymbol d) (away : ∀ p, p ≠ 0 → d p = 0) : Fixed T (B.read d Y) := by
  intro x
  have k : (fun p => character x p * d p) = d := by
    funext p
    by_cases hp : p = 0
    · subst p
      simp [character]
    rw [away p hp,mul_zero]
  rw [← B.trans, ← ContinuousLinearMap.mul_apply,
    ← B.mul _ _ (GoT.BorelCalculus.character_bdd x) h, k]

theorem free_atom (B : T.U.BorelCalculus) (v Y : T.H) (hv : Fixed T v)
    (unit : ‖v‖ = 1) (line : ∀ w : T.H, Fixed T w → ∃ c : ℂ, w = c • v) :
    (B.μ Y).real {0} = ‖⟪v,Y⟫_ℂ‖ ^ 2 := by
  let d := ({0} : Set E4).indicator (fun _ => (1 : ℂ))
  have zero (p : E4) (h : p ≠ 0) : d p = 0 := by simp [d,h]
  have one : d 0 = 1 := by simp [d]
  have hd : BddSymbol d := by
    refine ⟨measurable_const.indicator (measurableSet_singleton _),1,?_⟩
    intro p
    by_cases hp : p = 0
    · simp [hp,one]
    simp [zero p hp]
  obtain ⟨c,eq⟩ := line _ (atom_fixed B Y hd zero)
  have hc := symbol_fixed B hd hv Y
  rw [eq,inner_smul_right,inner_self_eq_norm_sq_to_K,unit,one] at hc
  have ce : c = ⟪v,Y⟫_ℂ := by simpa using hc
  have e : (fun p => ‖d p‖ ^ 2) = ({0} : Set E4).indicator (1 : E4 → ℝ) := by
    funext p
    by_cases hp : p = 0
    · simp [hp,one]
    simp [zero p hp,hp]
  have s := B.square d hd Y
  rw [eq,norm_smul,unit,mul_one,ce,e,integral_indicator_one (measurableSet_singleton _)] at s
  exact s.symm

#print axioms SectorHeat.atom_fixed
#print axioms SectorHeat.free_atom
end SectorHeat
