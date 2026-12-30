import OddThick
import VacuumLorentz
import VacuumMomentum
import GoT.Lib.Energy

/-!
# Odd fields have no invariant energy-weighted vacuum component
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open VacuumBalance CurrentBalance

theorem vac_inner (ht : Invariant T) (k : ℕ) (v : T.U.smooth) :
    ⟪(T.Ω : T.H), (T.U.energy k v : T.H)⟫_ℂ = ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ := by
  induction k with
  | zero => rw [PoincareRep.energy, pow_zero]; rfl
  | succ n ih =>
    change ⟪_, (((1 + T.U.P 0) ^ (n+1)) v : T.H)⟫_ℂ = _
    rw [pow_succ', Module.End.mul_apply, LinearMap.add_apply, Submodule.coe_add,
      inner_add_right, Energy.P_symm, momentum_zero T ht, Submodule.coe_zero,
      inner_zero_left, add_zero]
    exact ih

theorem odd_vac (s : Seed T) (ht : Invariant T) (hu : UniqueLine T)
    (V : T.L) (p : T.par V = -V) (f : Test) :
    ⟪(T.Ω : T.H), (T.field V f T.Ω : T.H)⟫_ℂ = 0 := by
  have v : turn T T.Ω = T.Ω := Subtype.ext (vacuum_lor ht hu (-1))
  have e := DFunLike.congr_fun (turn_field s V f) T.Ω
  simp only [Module.End.mul_apply, v, p, map_neg, LinearMap.neg_apply] at e
  have k := turn_adj (T := T) (T.field V f T.Ω) T.Ω
  rw [v, e, Submodule.coe_neg, inner_neg_right] at k
  linear_combination (1/2 : ℂ) * k

theorem no_fixed (s : Seed T) (ht : Invariant T) (hu : UniqueLine T)
    (V : T.L) (p : T.par V = -V) (f : Test) (k : ℕ) (w : T.H)
    (hw : ∀ y, T.U.trans y w = w) :
    ⟪w, (T.U.energy k (T.field V f T.Ω) : T.H)⟫_ℂ = 0 := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (hu w hw)
  rw [inner_smul_left, vac_inner ht, odd_vac s ht hu V p f, mul_zero]

#print axioms OddLocal.vac_inner
#print axioms OddLocal.odd_vac
#print axioms OddLocal.no_fixed
end OddLocal
