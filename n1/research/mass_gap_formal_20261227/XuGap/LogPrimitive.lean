import XuGap.LogMotion

/-!
# A single linear primitive before the direction or test is chosen

The radial integral here is over a finite interval at fixed external
energy. It imposes no boundedness condition as that energy decreases.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {u z : WeylPair} {s a d b : V}

variable (A : MovingSite F x u z s a d b) {r c : ℝ}

theorem MultipletChart.logN_add (hx : x ≠ 0) (d f : V) (s : V) (c t : ℝ) :
    C.logN x s (d+f) c t = C.logN x s d c t + C.logN x s f c t := by
  have h := two_sites (Real.exp_pos t) hx
  simp only [MultipletChart.logN,C.lineN_eq h,map_add,LinearMap.add_apply,
    Pi.add_apply,add_sub_add_comm,smul_add]

theorem MultipletChart.logN_scale (hx : x ≠ 0) (d s : V) (k : ℂ) (c t : ℝ) :
    C.logN x s (k • d) c t = k • C.logN x s d c t := by
  have h := two_sites (Real.exp_pos t) hx
  simp only [MultipletChart.logN,C.lineN_eq h,map_smul,LinearMap.smul_apply,
    Pi.smul_apply,← smul_sub,smul_comm _ k]

def MultipletChart.primitive (hx : x ≠ 0) (hs : SingleParity F false s)
    (upper : ℝ → ℝ) : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H where
  toFun y c := ∫ t in (0:ℝ)..upper c, C.logN x s (F.oneForm (spaceVector x) y) c t
  map_add' y w := by
    funext c
    rw [Pi.add_apply,← intervalIntegral.integral_add
      ((C.logN_cont hs (F.oneForm_odd _ y) hx c).intervalIntegrable _ _)
      ((C.logN_cont hs (F.oneForm_odd _ w) hx c).intervalIntegrable _ _)]
    simp only [map_add,C.logN_add hx]
  map_smul' k y := by
    funext c
    rw [Pi.smul_apply,RingHom.id_apply,← intervalIntegral.integral_smul]
    simp only [map_smul,C.logN_scale hx]

include A in
theorem MovingSite.integrated (hx : x ≠ 0) (hc : 0 < c) (t : ℝ) :
    C.lineW x s a (Real.exp t) c - C.lineW x s a 1 c =
      J.rayAct u c (∫ w in (0:ℝ)..t, C.logN x s d c w) +
      bandAct (Z.spinBandBar c (conj z)) false (∫ w in (0:ℝ)..t, C.logM x s a d b c w) := by
  have ht := log_displacement (J.rayAct u c) (bandAct (Z.spinBandBar c (conj z)) false)
    (fun w => C.lineW x s a (Real.exp w) c) (C.logN x s d c) (C.logM x s a d b c) 0 t
    ((C.logN_cont A.scalar A.velocity hx c).intervalIntegrable _ _)
    ((A.logM_cont C hx c).intervalIntegrable _ _) (fun w _ => A.outward C hx hc w)
  simpa only [Real.exp_zero] using ht

#print axioms XuGap.MultipletChart.logN_add
#print axioms XuGap.MultipletChart.logN_scale
#print axioms XuGap.MovingSite.integrated

end XuGap
