import ChargeLimit.WardSpin
import ChargeLimit.WardBoundary

/-! A compact two-point trial with the divergence in the
second position and an arbitrary one-field spectator. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent)
open Physical.Frames (coefficient block kernel expand)
variable {z y : ℂ} {α : Fin 4}
variable {f h : Test} (hh : HasCompactSupport (⇑h)) (hf : HasCompactSupport (⇑f))

def trial (hh : HasCompactSupport (⇑h)) (hf : HasCompactSupport (⇑f)) : Input 2 where
  labels := fun _ => .bilinear true
  tests := ![h,f]
  compact := by
    intro i
    fin_cases i
    · exact hh
    exact hf

def first (a : Paper.Field) : Fin 1 → Paper.Field := fun _ => a

lemma insertion_pair (W : IsWightman T) (a b : Paper.Field) (μ : Fin 4) :
    insertion W (append (first a) b) (trial hh hf) (Fin.last 1) μ =
      ⟪T.vacuum,(T.field a h
        (T.field b (partialTest f μ) (vacuum (kin W))) : T.H)⟫_ℂ := by
  have h0 : append (first a) b 0 = a := earlier (first a) b 0
  have h1 : append (first a) b (Fin.succ 0) = b := final (first a) b
  have hp : partials (trial hh hf) (Fin.last 1) μ 0 = h := by
    rw [partials,Function.update_of_ne (by decide : (0:Fin 2) ≠ Fin.last 1)]
    rfl
  have hq : partials (trial hh hf) (Fin.last 1) μ (Fin.succ 0) = partialTest f μ := by
    change partials _ _ _ (Fin.last 1) = _
    rw [partials,Function.update_self]
    rfl
  simp only [insertion,List.ofFn_succ,List.ofFn_zero,h0,h1,hp,hq]
  rfl

theorem spin_pair (W : IsWightman T) (a : Paper.Field) (z y : ℂ) (α : Fin 4) :
    (∑ μ, ∑ b, lorentzRows z y μ α b *
      insertion W (append (first a) b) (trial hh hf) (Fin.last 1) μ) =
        Complex.I * ⟪T.vacuum,
          (T.field a h (divCurrent T z y α f (vacuum (kin W))) : T.H)⟫_ℂ := by
  simp only [lorentzRows,insertion_pair hh hf,divCurrent,expand,LinearMap.sum_apply,
    LinearMap.smul_apply,map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,
    inner_sum,inner_smul_right,Finset.mul_sum,mul_assoc]

end ChargeLimit.LatticeWard
