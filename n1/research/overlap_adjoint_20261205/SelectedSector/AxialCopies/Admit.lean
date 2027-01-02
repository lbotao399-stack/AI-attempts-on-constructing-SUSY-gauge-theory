import AxialCopies.Threshold

/-! Convert only the original depth and length ceilings, actual flag inclusion, and the nonzero channel amplitudes into all the comparison inputs. No inverse Hessian or component bounds enter. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (parent distance_le distance_self distance_symm distance_add distance_reverse)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {x y : Site (l*m)} {i j : Fin 4}

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
variable {z : Site m}

open PhysicalWindows (Coordinate)
open PatchGap (Label Plaquette Predictor Data oriented loop word linear coord)
variable {H S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

open PhysicalWindows (activeSet liveLinks near walk)
open PatchGap (Bond price flipCost curlCost)
open Sprint19
variable {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {tree : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B : ℕ} {t δ r A D : ℝ} {h : H}
    {e : Link (l*m)} {c : Fin 3}

variable {k : ℝ} {s : Finset (Bond S T I)}

def inversePrice (d : Terms H l m) (h : H) :=
  |(d.channel h * d.fine h)⁻¹| + |(d.channel h * d.noise h)⁻¹|

structure Admitted (a : Geometry H l m S T J K I) (d : Terms H l m) (V : Config m)
    (seeds : Finset (ActualNativeFaceSelectorBall851.Site m)) (h : H)
    (F C R B : ℕ) (s : Finset (Bond S T I)) (t δ r k : ℝ) : Prop where
  odd : l = 2*(l/2)+1
  positive : Positive a h
  lengths : ∀ b, (a.bond h b).Length F C
  templates : ∀ b, (a.bond h b).b ∈ s
  size : 8*l+1 + 2*F + C ≤ R
  range : 8*(2*R)+1 ≤ B*l
  period : 2*B+1 < m
  margin : (↑(9*B):ℝ) ≤ 10*r
  flags : bad V δ ⊆ seeds
  nn : 0 ≤ δ
  pos : 0 < t
  bound : δ ≤ k*t
  small : t ≤ threshold l R B F C k s
  direct : d.channel h * d.fine h ≠ 0
  noise : d.channel h * d.noise h ≠ 0

theorem Admitted.controls (q : Admitted a d V seeds h F C R B s t δ r k) :
    Controls a d V seeds h F C R B t δ r (inversePrice d h) (slopeCap B F C k s) := by
  have hk := nonneg_of_mul_nonneg_left (q.nn.trans q.bound) q.pos
  refine ⟨q.odd,q.positive,q.lengths,q.size,q.range,q.period,q.margin,q.flags,q.nn,
    (reaches q.bound ceiling_flip q.nn).trans (delayed hk q.pos q.small).le,
    fun b => chart hk q.pos q.small q.bound q.nn (q.templates b),
    mul_nonneg (slopeCap_nn hk) q.pos.le,reaches q.bound ceiling_curl q.nn,
    fun b => reaches q.bound (ceiling_cost (q.templates b)) q.nn,q.direct,q.noise,?_,?_⟩
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)) _

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.inversePrice
#print axioms XuGap.AxialCopies.Admitted
#print axioms XuGap.AxialCopies.Admitted.controls
