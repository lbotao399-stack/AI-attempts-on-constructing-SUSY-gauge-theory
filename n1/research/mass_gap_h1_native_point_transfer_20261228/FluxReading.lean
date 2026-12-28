import D4Bridge.FluxClosure
import D4Bridge.TwoScaleFlux

/-! Use one measurement at each radius. Reweighting acts on the measured sequence before taking the quotient. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {I V : Type} [AddCommGroup V] [Module ℂ V]
    (P₀ : Separated I V) (q : Module.End ℂ V)
variable {T : Type} [AddCommGroup T] [Module ℂ T]

abbrev AnnularPair (T V I : Type) [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V] :=
  T →ₗ[ℂ] V →ₗ[ℂ] (ℕ → I → ℂ)

def weightPair (r : ℕ → ℂ) (L : AnnularPair T V I) : AnnularPair T V I :=
  LinearMap.mk₂ ℂ (fun h v n => r n • L h v n)
    (by intros; ext; simp [mul_add]) (by intros; ext; simp [mul_left_comm])
    (by intros; ext; simp [mul_add]) (by intros; ext; simp [mul_left_comm])

def throughFlux (L : AnnularPair T V I) :
    T →ₗ[ℂ] V →ₗ[ℂ] ((ℕ → I → ℂ) ⧸ fluxSeries P₀ q) :=
  LinearMap.mk₂ ℂ (fun h v => (fluxSeries P₀ q).mkQ (L h v))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem through_read (L : AnnularPair T V I) (h : T) (v : V) :
    throughFlux P₀ q L h v = (fluxSeries P₀ q).mkQ (L h v) := rfl

theorem through_pair (R : RotationFields V) (D : RotationTests T) (L : AnnularPair T V I) :
    R.flux D (throughFlux P₀ q L) = (fluxSeries P₀ q).mkQ (R.flux D L) := by
  simp only [RotationFields.flux,RotationFields.fluxRow,through_read,map_sub,map_add]

theorem transposed_pair {move : I → I}
    (step : ∀ i v, P₀.eval i (q v) = P₀.eval (move i) v) {L : AnnularPair T V I}
    (fit : ∀ h v, L h v ∈ fluxSeries P₀ 1)
    (ward : ∀ h v i, ∀ᶠ n in atTop, L h (q v) n i = L h v n (move i))
    (h : T) (v : V) : L h (q v) ∈ fluxSeries P₀ q := by
  have e := flux_readout P₀ q (f := L h (q v)) (g := fun n i => L h v n (move i)) (ward h v)
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact e.trans ((Submodule.Quotient.mk_eq_zero _).mpr (flux_transpose P₀ q step (fit h v)))

#print axioms XuGap.NativeSchwartz.AnnularPair
#print axioms XuGap.NativeSchwartz.weightPair
#print axioms XuGap.NativeSchwartz.throughFlux
#print axioms XuGap.NativeSchwartz.through_read
#print axioms XuGap.NativeSchwartz.through_pair
#print axioms XuGap.NativeSchwartz.transposed_pair
end XuGap.NativeSchwartz
