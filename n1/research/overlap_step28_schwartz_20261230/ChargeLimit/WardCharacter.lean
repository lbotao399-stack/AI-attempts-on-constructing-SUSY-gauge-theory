import ChargeLimit.WardSquare
import ChargeLimit.SwitchDiv

/-! An exact, countable two-point criterion for conservation.
No cyclic word-core assumption is needed on the given sector. -/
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
open Physical (TestFamily conserved supported)

def Conserves (B : TestFamily) (D : Data) (z y : ℂ) :=
  ∀ n (f : ↥(B.atRadius n)), ∀ α : Fin 4, α = 0 ∨ α = 2 →
    square D z y α (supported.compact (B.inside n f.property)) = 0

lemma extend (W : IsWightman T)
    (h : ∀ α, Physical.Frames.DivComponent T z y α) : conserved T z y := by
  intro α f d hd
  have hd' : d = partialTest f := funext fun μ =>
    SchwartzMap.ext fun x => (hd μ x).trans (Physical.partial_eq f μ x).symm
  rw [hd']
  change divCurrent T z y α f = 0
  have hz (n : ℕ) : divCurrent T z y α (cut n f) = 0 :=
    h α _ ((isCompact_closedBall (0:X) _).of_isClosed_subset
      (isClosed_tsupport _) (cut_support n f))
  have he (u v : T.domain) : ⟪(u:T.H),(divCurrent T z y α f v:T.H)⟫_ℂ = 0 := by
    have ht := (Physical.div_continuous (Physical.base W) z y α u v).continuousAt.tendsto.comp
      (Physical.cut_tendsto f)
    exact tendsto_nhds_unique ht (by
      simp only [Function.comp_def,hz,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]
      exact tendsto_const_nhds)
  exact LinearMap.ext fun v => Subtype.ext (inner_self_eq_zero.mp (he _ v))

theorem character (B : TestFamily) (W : IsWightman T) (z y : ℂ) :
    Conserves B (sector T) z y ↔ conserved T z y := by
  constructor
  · intro h
    apply extend W
    apply B.two_divergences W
    · exact fun n f => (detect _ W z y 0).mp (h n f 0 (.inl rfl))
    exact fun n f => (detect _ W z y 2).mp (h n f 2 (.inr rfl))
  intro h n f α _
  exact (detect _ W z y α).mpr (h α f _ (Physical.partial_eq f))

end ChargeLimit.LatticeWard
