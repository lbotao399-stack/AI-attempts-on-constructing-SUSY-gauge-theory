import KernelSum

/-!
# Uniform comparison of the lifted word with the centered Dirac operator
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeBandOperatorMoments (KOp_summable)
open XuGap.ActualNativeGlobalBand (globalWidth globalWidth_pos)
variable {α β : Type} [Fintype α] [Fintype β]
  {T : Directions (Section α)} {v : Section α} {b : ℝ}

def offsetResidual (T : Directions (Section α)) (v : Section α) (z : Index) :=
  ride T (readPath z) v - (v + ∑ i, (z i:ℂ) • meanDelta (T i) v)

theorem affine_site (T : Directions (Section α)) (k : ℕ) (v : Section α) (x : α) :
    HasSum (fun z => (spinPath T k v z - spinOp (KOp k z) (offsetResidual T v z)) x)
      (((1/2:ℂ) • discreteSlash T v) x) := by
  have a := affine_sum k (v x) (fun i => meanDelta (T i) v x) 1
  rw [PiLp.smul_apply,discreteSlash_apply]
  convert a using 1
  funext z
  rw [spinPath,offsetResidual,map_sub,sub_sub_cancel,spinOp_apply,one_smul]
  congr 1

theorem word_taylor (k : ℕ) (a : secondAt T v b) (hb : 0 ≤ b) :
    ‖fullWord T k v - (1/2:ℂ) • discreteSlash T v‖ ≤ b*secondMoment := by
  obtain ⟨s,price⟩ := spin_weight k (offsetResidual T v) hb (offset_cost a hb)
  have d := (word_series T k v).sub s.hasSum
  have e : fullWord T k v - (∑' z, spinOp (KOp k z) (offsetResidual T v z)) =
      (1/2:ℂ) • discreteSlash T v := by
    apply PiLp.ext
    intro x
    let f := PiLp.proj (𝕜:=ℂ) 2 (fun _ : α => Spin) x
    exact (f.hasSum d).unique (affine_site T k v x)
  rw [←e,sub_sub_cancel]
  exact price

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.affine_site
#print axioms XuGap.MagneticGrid.word_taylor
