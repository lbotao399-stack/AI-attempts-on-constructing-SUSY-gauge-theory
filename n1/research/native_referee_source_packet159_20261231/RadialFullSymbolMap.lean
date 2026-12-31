import RadialOrdinaryDerivative
import RlExtend

/-! The exact full radial Wick symbol descends to actual classical labels.
The only nonlinear geometric source law is the literal radial evaluation
identity (proved on paper by finite jets). Existing complexify and
symbol_zero prove descent and freeNull inclusion without redoing any
superalgebra separation. -/
noncomputable section
open LatticeGap LatticeDag LatticeDag.RingSplit.FreeModel
namespace LinearJets.RadialRaw

/-- Actual finite radial evaluation identity, all Φ.Free includes radial. -/
def RadialEvaluation : Prop := ∀ (Φ : Smooth), Φ.Free → ∀ P : Raw,
    Φ.value P = linValue Φ (expand P)

theorem full_symbol_zero_of_eval (h : RadialEvaluation) {P : Raw}
    (hP : ∀ Φ : Smooth, Φ.Free → Φ.value P = 0) : RadialWick.fullSymbol P = 0 := by
  rw [←expand_symbol,AlgHom.comp_apply]
  apply symbol_zero
  apply complexify
  intro Φ hΦ
  rw [←h Φ hΦ,hP Φ hΦ]

theorem full_symbol_classical_zero (h : RadialEvaluation) {P : Raw}
    (hP : P ∈ classicalZero) : RadialWick.fullSymbol P = 0 := by
  apply full_symbol_zero_of_eval h
  intro Φ hΦ
  rw [classicalZero,Submodule.mem_iInf] at hP
  exact hP Φ

def fullClassical (h : RadialEvaluation) : Classical →ₗ[ℂ] Alg :=
  classicalZero.liftQ RadialWick.fullSymbol.toLinearMap fun P hP => full_symbol_classical_zero h hP

def fullLabel (h : RadialEvaluation) : Label →ₗ[ℂ] Alg := (fullClassical h).comp labels.subtype

theorem fullLabel_mk (h : RadialEvaluation) (V : Label) (P : Raw)
    (hP : V.1 = classicalZero.mkQ P) : fullLabel h V = RadialWick.fullSymbol P := by
  change fullClassical h V.1 = _
  rw [hP]; rfl

theorem freeNull_maps_zero (h : RadialEvaluation) {V : Label} (hV : V ∈ freeNull) : fullLabel h V=0 := by
  obtain ⟨P,hP⟩ := LatticeDag.Symmetry.exists_raw V
  rw [fullLabel_mk h V P hP]
  apply full_symbol_zero_of_eval h
  intro Φ hΦ
  rw [freeNull,Submodule.mem_iInf] at hV
  have t := hV ⟨Φ,hΦ⟩
  change Φ.eval V.1=0 at t
  rw [hP] at t
  exact t

/-- Converse is exactly the remaining ordinary free-packet detection law,
which is not the previous unconstrained complex-wave separation. -/
def OrdinaryFreeKernel : Prop := ∀ (P : Raw), symbol P=0 → ∀ Φ : Smooth,
    Φ.Free → linValue Φ P=0

theorem ker_fullLabel (h : RadialEvaluation) (d : OrdinaryFreeKernel) :
    LinearMap.ker (fullLabel h) = freeNull := by
  ext V
  constructor
  · intro v
    obtain ⟨P,hP⟩ := LatticeDag.Symmetry.exists_raw V
    change fullLabel h V=0 at v
    rw [fullLabel_mk h V P hP,←expand_symbol,AlgHom.comp_apply] at v
    rw [freeNull,Submodule.mem_iInf]
    intro Φ
    change Φ.1.eval V.1=0
    rw [hP]
    change Φ.1.value P=0
    rw [h _ Φ.2]
    exact d _ v _ Φ.2
  · exact freeNull_maps_zero h

#print axioms LinearJets.RadialRaw.full_symbol_zero_of_eval
#print axioms LinearJets.RadialRaw.fullLabel
#print axioms LinearJets.RadialRaw.freeNull_maps_zero
#print axioms LinearJets.RadialRaw.ker_fullLabel
end LinearJets.RadialRaw
