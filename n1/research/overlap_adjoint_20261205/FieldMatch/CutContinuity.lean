import PairOrbit

/-!
# Norm continuity of the finite-band spectral calculus

Only the part of the multiplier on the compact positive-energy cone
below the cut is used. No separability of the operator space is assumed.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : JointSpectrum H)

theorem compact_cost {u : FourMomentum → ℂ} (hu : BoundedSymbol u)
    (e r : ℝ) (hr : 0 ≤ r) (h : ∀ p ∈ closedBall (0:FourMomentum) e, ‖u p‖ ≤ r) :
    ‖J.read u * J.cut e‖ ≤ r := by
  let a := fun p : FourMomentum => if ‖p.2‖ ≤ p.1 then u p * energySymbol e p else 0
  have k (p : FourMomentum) : ‖a p‖ ≤ r := by
    by_cases hp : ‖p.2‖ ≤ p.1
    · by_cases hpe : p.1 ≤ e
      · rw [show a p = u p by simp [a,hp,energySymbol,hpe]]
        apply h
        rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,
          abs_of_nonneg ((norm_nonneg _).trans hp)]
        exact max_le hpe (hp.trans hpe)
      simp [a,hp,energySymbol,hpe,hr]
    simp [a,hp,hr]
  have ha : BoundedSymbol a :=
    ⟨Measurable.ite (measurableSet_le measurable_snd.norm measurable_fst)
      (hu.product (energySymbol_bounded e)).1 measurable_const,r,k⟩
  rw [JointSpectrum.cut,← J.mul hu (energySymbol_bounded e),
    J.congr (hu.product (energySymbol_bounded e)) ha (fun p hp => by simp [a,hp])]
  exact J.cost ha r k

theorem compact_read (u : FourMomentum → FourMomentum → ℂ)
    (b : ∀ x, BoundedSymbol (u x))
    (c : Continuous (Function.uncurry u)) (e : ℝ) :
    Continuous fun x => J.read (u x) * J.cut e := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hc := ((isCompact_closedBall x 1).prod
    (isCompact_closedBall (0:FourMomentum) e)).uniformContinuousOn_of_continuous c.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hc (ε/2) (half_pos hε)
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro y hy
  rw [dist_eq_norm,← sub_mul,← J.sub (b y) (b x)]
  refine lt_of_le_of_lt (compact_cost J ((b y).diff (b x)) e (ε/2)
    (half_pos hε).le ?_) (half_lt_self hε)
  intro p hp
  rw [← dist_eq_norm]
  have hy1 := lt_min_iff.mp hy
  exact (h (y,p) ⟨hy1.2.le,hp⟩ (x,p) ⟨mem_closedBall_self zero_le_one,hp⟩
    (by simpa [Prod.dist_eq,hδ] using hy1.1)).le

theorem continuous_mid (e : ℝ) :
    Continuous fun x => J.read (euclidean_wave x) * J.cut e := by
  apply compact_read J _ euclidean_bounded
  unfold Function.uncurry euclidean_wave translationWave timePhase
  fun_prop

theorem continuous_end (d : ℝ) :
    Continuous fun x => J.read (external_wave x d) * J.cut d := by
  apply compact_read J _ (fun x => external_bounded x d)
  unfold Function.uncurry external_wave translationWave timePhase
  fun_prop

#print axioms XuGap.EnergyUnits.compact_cost
#print axioms XuGap.EnergyUnits.compact_read
#print axioms XuGap.EnergyUnits.continuous_mid
#print axioms XuGap.EnergyUnits.continuous_end
end EnergyUnits
end XuGap
