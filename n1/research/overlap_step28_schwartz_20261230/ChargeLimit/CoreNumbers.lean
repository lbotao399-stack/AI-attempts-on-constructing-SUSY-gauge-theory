import ChargeLimit.BoundaryForms
import ChargeLimit.EnergyNumbers
import ChargeLimit.PreTheory

/-! A scalar criterion on ordered tables. In particular no Hilbert space,
group representation, field, domain, or bounds on operators are inputs.
The cone inequalities are kept separate for the derivation from Ward data. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered

structure CoreNumbers (m : Word → ℂ) : Prop where
  unit : m [] = 1
  positive : Positive (entry m)
  invariant : Invariant (entry m)
  ergodic : Ergodic (entry m)
  local_ : ∀ l r (f g : Test), (∀ x ∈ tsupport f, ∀ y ∈ tsupport g,
    lorentzForm (x-y) (x-y) < 0) → ∀ u v,
    entry m u ((l,f)::(r,g)::v) =
      (open Classical in if l.fermionic ∧ r.fermionic then -1 else 1 : ℂ) *
        entry m u ((r,g)::(l,f)::v)
  antisymmetric : ∀ ρ σ α f u v, entry m u ((.strength ρ σ α,f)::v) =
    -entry m u ((.strength σ ρ α,f)::v)

variable {T : QuantumTheory} {D : Data}

theorem CoreNumbers.fields (h : CoreNumbers D.moment) (r : Ordered.Regular D) :
    FieldNumbers D.moment where
  unit := h.unit
  positive := h.positive
  linear l z f g u v := (r.entry_form l u v).linear z f g
  tempered l u v := (r.entry_form l u v).continuous
  local_ := h.local_
  antisymmetric := h.antisymmetric

namespace Realization

lemma unit (W : PreTheory T) : vacuumNumber (kinBase W.toSectorBase) [] = 1 := by
  change ⟪T.vacuum,T.vacuum⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K,W.vacuum_unit]
  simp

lemma ergodic (W : PreTheory T) : Ergodic (entry (vacuumNumber (kinBase W.toSectorBase))) := by
  let B := W.toSectorBase
  let h := invariant (kinBase B)
  apply ((space B).unique_iff h (unit W)).mpr
  intro x hx
  obtain ⟨z,hz⟩ := W.vacuum_unique x (fun a => (intertwine B h a 1 x).symm.trans (hx a))
  refine ⟨z,?_⟩
  change x = z • evaluation (kinBase B) (ket [])
  rw [evaluation_ket]
  exact hz

theorem core (W : PreTheory T) : CoreNumbers (vacuumNumber (kinBase W.toSectorBase)) where
  unit := unit W
  positive := positive _
  invariant := invariant _
  ergodic := ergodic W
  local_ l r f g hs u v := by
    let V := kinBase W.toSectorBase
    rw [← inner_eq,← inner_eq]
    change ⟪(vec V u:T.H),(T.field l f (T.field r g (vec V v)):T.H)⟫_ℂ =
      _ * ⟪(vec V u:T.H),(T.field r g (T.field l f (vec V v)):T.H)⟫_ℂ
    rw [W.local_ l r f g hs,Submodule.coe_smul,inner_smul_right]
  antisymmetric ρ σ α f u v := by
    let V := kinBase W.toSectorBase
    rw [← inner_eq,← inner_eq]
    change ⟪(vec V u:T.H),(T.field (.strength ρ σ α) f (vec V v):T.H)⟫_ℂ =
      -⟪(vec V u:T.H),(T.field (.strength σ ρ α) f (vec V v):T.H)⟫_ℂ
    rw [W.antisymmetric,Submodule.coe_neg,inner_neg_right]

end Realization
end ChargeLimit.GNS
