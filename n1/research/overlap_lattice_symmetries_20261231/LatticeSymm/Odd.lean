import LatticeSymm.Components
import LatticeDag.Split.Descend

/-! A fourth power of one current law implies the oddness of the named
current, and the specified mirror then has odd parity as well. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm

variable {ρ σ : Fin 4} {κ : SL2 × SL2} {n : Names}

theorem component_twice (t : QuarterCurrent n) (h : ρ ≠ σ) (l : IsLift ρ σ κ) (ν : Fin 4) (γ : Fin 2) :
    lquarter ρ σ (lquarter ρ σ (n.J (ν + 1) γ)) =
      ((dirSign σ ν : ℂ) * dirSign σ (Equiv.swap ρ σ ν)) •
        ∑ α, ((κ.1⁻¹).1 * (κ.1⁻¹).1) γ α • n.J (ν + 1) α := by
  have e := (component_law n).mp t ρ σ h κ l
  simp only [e, map_smul, map_sum, Equiv.swap_apply_self, Matrix.mul_apply,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring

theorem inverse_four (h : ρ ≠ σ) (l : IsLift ρ σ κ) :
    ((κ.1⁻¹).1 * (κ.1⁻¹).1) * ((κ.1⁻¹).1 * (κ.1⁻¹).1) = -1 := by
  have e : κ.1 * (κ.1 * (κ.1 * κ.1)) = -1 := congrArg Prod.fst (lift_four h l)
  have i := congrArg Inv.inv e
  simp only [_root_.mul_inv_rev, mul_assoc] at i
  rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_assoc, i]
  simp

theorem odd_current (t : QuarterCurrent n) (μ : Fin 4) (γ : Fin 2) :
    lpar (n.J μ γ) = -n.J μ γ := by
  obtain ⟨ν, rfl⟩ := (Equiv.addRight (1 : Fin 4)).surjective μ
  change lpar (n.J (ν + 1) γ) = _
  have h : (3 : Fin 4) ≠ 0 := by decide
  obtain ⟨κ, l⟩ := exists_lift h
  let A := (κ.1⁻¹).1 * (κ.1⁻¹).1
  let e : ℂ := (dirSign 0 ν : ℂ) * dirSign 0 (Equiv.swap 3 0 ν)
  have ee : e * e = 1 := by
    unfold e
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul, dirSign_sq,
      dirSign_sq, Complex.ofReal_one, one_mul]
  have two (i) : lquarter 3 0 (lquarter 3 0 (n.J (ν + 1) i)) =
      e • ∑ α, A i α • n.J (ν + 1) α := component_twice t h l ν i
  rw [← lquarter_four h, two]
  have step : (e • ∑ α, A γ α • e • ∑ β, A α β • n.J (ν + 1) β) =
      (e * e) • ∑ β, (A * A) γ β • n.J (ν + 1) β := by
    simp only [Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring
  simp only [map_smul, map_sum, two]
  rw [step, ee, one_smul, show A * A = -1 from inverse_four h l]
  simp [Matrix.one_apply]

theorem odd_names (t : QuarterCurrent n) (m : NameList.MirrorNames n) : Energy.OddNames n := by
  intro μ α
  refine ⟨odd_current t μ α, ?_⟩
  have b : n.Jb μ α = -(Action.sg μ • NameList.ρ (n.J μ α)) := by
    rw [m.J, smul_neg, neg_neg, smul_smul, Action.sg_sq, one_smul]
  rw [b, map_neg, map_smul, ← NameList.ρ_lpar, odd_current t, map_neg, smul_neg]

end LatticeSymm

#print axioms LatticeSymm.component_twice
#print axioms LatticeSymm.inverse_four
#print axioms LatticeSymm.odd_current
#print axioms LatticeSymm.odd_names
