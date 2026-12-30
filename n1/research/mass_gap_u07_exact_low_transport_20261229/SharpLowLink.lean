import XuGap.SharpLowSeries
import XuGap.SharpLowBorel
import XuGap.ActualU1SourceWellDefinedU01
import XuGap.Sprint07ActualOverlap

/-!
# Measurability from the actual link coordinates

This proof uses the literal series on the whole configuration space.
It does not discard the set on which the gauge factor vanishes.
-/

noncomputable section
open LinearMap XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1SourceWellDefinedU01
open scoped Matrix Matrix.L2OpNorm
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n]

theorem link_map : Borel (dirac (n := n)) := by
  letI : MeasurableSpace (Op n) := borel _
  haveI : BorelSpace (Op n) := ⟨rfl⟩
  have hH : Continuous (fun U : Config n => wilsonH U) := wilsonH_continuous
  have hS : Continuous (fun U : Config n => slack (wilsonH U)) :=
    continuous_const.sub (continuous_const.smul (hH.pow 2))
  have hA : Measurable (fun U : Config n =>
      ∑' k : ℕ, (signCoeff k : ℂ) • (slack (wilsonH U))^k) :=
    borel_series (fun k U => (signCoeff k : ℂ) • (slack (wilsonH U))^k)
      (fun k => (continuous_const.smul (hS.pow k)).measurable)
  have hP : Measurable (fun U : Config n => polarity (wilsonH U)) :=
    (continuous_const.smul hH).measurable.mul hA
  have hD : Measurable (overlap (n := n)) :=
    measurable_const.smul (measurable_const.add (measurable_const.mul hP))
  let L : Op n ≃ₗ[ℂ] (Fine n →L[ℂ] Fine n) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hL : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
  exact hL.measurable.comp hD

theorem link_borel {Ω : Type*} [MeasurableSpace Ω] {u : Ω → Config n} (h : Measurable u) :
    Borel (fun ω => dirac (u ω)) := by
  have hd := link_map (n := n)
  unfold Borel at hd ⊢
  exact hd.comp h

#print axioms XuGap.SharpLow.link_map
#print axioms XuGap.SharpLow.link_borel

end XuGap.SharpLow
