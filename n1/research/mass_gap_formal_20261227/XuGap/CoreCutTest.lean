import XuGap.ChartAssembly

/-!
# Equality on equal finite-energy cuts determines formal core operators

First remove the output cutoff against an arbitrary fixed finite-energy
input. Then use formal adjoints to pass to all smooth inputs. Neither
operator needs to be bounded in the ambient Hilbert norm.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H)
    {A B A' B' : Module.End ℂ J.resolution.smooth}

theorem JointSpectrum.core_on_band
    (h : ∀ d : ℝ, 0 ≤ d → ∀ x y : H,
      ⟪(J.input d).includeBand x,A ((J.input d).includeBand y)⟫_ℂ =
        ⟪(J.input d).includeBand x,B ((J.input d).includeBand y)⟫_ℂ)
    (d : ℝ) (y : H) :
    A ((J.input d).includeBand y) = B ((J.input d).includeBand y) := by
  apply Subtype.ext
  apply ext_inner_left ℂ
  intro x
  apply tendsto_nhds_unique ((J.cut_tendsto x).inner tendsto_const_nhds)
  refine ((J.cut_tendsto x).inner tendsto_const_nhds).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)] with n hn
  have e := h n (Nat.cast_nonneg n) x (J.cut d y)
  rw [J.include_twice hn] at e
  exact e.symm

theorem JointSpectrum.core_from_bands (ha : CoreAdjoint A A') (hb : CoreAdjoint B B')
    (h : ∀ d : ℝ, 0 ≤ d → ∀ x y : H,
      ⟪(J.input d).includeBand x,A ((J.input d).includeBand y)⟫_ℂ =
        ⟪(J.input d).includeBand x,B ((J.input d).includeBand y)⟫_ℂ) :
    A = B := by
  apply LinearMap.ext
  intro y
  apply ext_inner_right ℂ
  intro x
  rw [ha,hb]
  change ⟪(y:H),(A' x:H)⟫_ℂ = ⟪(y:H),(B' x:H)⟫_ℂ
  apply tendsto_nhds_unique ((J.cut_tendsto y).inner tendsto_const_nhds)
  refine ((J.cut_tendsto y).inner tendsto_const_nhds).congr' (Eventually.of_forall fun n => ?_)
  change ⟪(J.input n).includeBand y,B' x⟫_ℂ = ⟪(J.input n).includeBand y,A' x⟫_ℂ
  rw [← ha,← hb,J.core_on_band h]

#print axioms XuGap.JointSpectrum.core_on_band
#print axioms XuGap.JointSpectrum.core_from_bands

end XuGap
