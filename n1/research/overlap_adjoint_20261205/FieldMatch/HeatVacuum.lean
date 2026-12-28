import HeatClock
import EuclideanPair

/-!
# Undoing the reflected damping on a fixed band of the same joint measure
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

def heatInverse (s K : ℝ) (p : FourMomentum) : ℂ :=
  Real.exp (s * min (max p.1 0) K)

theorem heatInverse_norm {s : ℝ} (hs : 0 ≤ s) (K : ℝ) (p : FourMomentum) :
    ‖heatInverse s K p‖ ≤ Real.exp (s*K) := by
  rw [heatInverse,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)

theorem heatInverse_bdd {s : ℝ} (hs : 0 ≤ s) (K : ℝ) :
    BoundedSymbol (heatInverse s K) :=
  ⟨by unfold heatInverse; fun_prop, _, heatInverse_norm hs K⟩

omit [CompleteSpace H] in
theorem heat_undo (S : JointSpectrum H) {s K : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ K) :
    S.read (heatInverse s K) * S.read (euclidean_wave (s,0)) * S.cut K = S.cut K := by
  have m := heatInverse_bdd hs K
  have n := euclidean_bounded (s,0)
  rw [JointSpectrum.cut, ← S.mul m n, ← S.mul (m.product n) (energySymbol_bounded K)]
  apply congrArg S.read
  funext p
  by_cases hp : p.1 ≤ K
  · have h := min_eq_left (max_le hp hk)
    simp [heatInverse,euclidean_wave,translationWave,timePhase,abs_of_nonneg hs,
      h,neg_mul,← Complex.exp_add]
  simp [energySymbol,hp]

omit [CompleteSpace H] in
theorem heat_low_vector {s K : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ K)
    (v : H) (hv : S.cut K v = v) :
    ‖v‖ ≤ Real.exp (s*K) * ‖S.read (euclidean_wave (s,0)) v‖ := by
  have eq := congrArg (fun A : H →L[ℂ] H => A v) (heat_undo S hs hk)
  simp only [ContinuousLinearMap.mul_apply,hv] at eq
  exact (congrArg norm eq.symm).trans_le
    (((S.read _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (S.cost (heatInverse_bdd hs _) _ (heatInverse_norm hs _)) (norm_nonneg _)))

def heatBound (S : JointSpectrum H) (Ω : H) (R : ℝ → ℝ → H →L[ℂ] H) (C p : ℝ) : Prop :=
  ∀ᶠ t in atTop, ∃ z : H, ‖z‖ ≤ C * Real.exp (-p*t) ∧
    ∀ K : ℝ, 1 ≤ K → S.cut K z = S.read (euclidean_wave (Real.exp (-t/2),0)) (R t K Ω)

def heatCompatible (S : JointSpectrum H) (R : ℝ → ℝ → H →L[ℂ] H) : Prop :=
  ∀ t, 0 ≤ t → ∀ d K, 0 < d → d ≤ K → S.cut d * R t K * S.cut d = R t d

variable {R : ℝ → ℝ → H →L[ℂ] H} {p C : ℝ}

omit [CompleteSpace H] in
theorem heat_vacuum_bound (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    (h : heatBound S Ω R C p) :
    ∀ᶠ t in atTop, ∀ K : ℝ, 1 ≤ K →
      ‖R t K Ω‖ ≤ Real.exp (Real.exp (-t/2)*K) * (C * Real.exp (-p*t)) := by
  filter_upwards [h,eventually_ge_atTop 0] with t ht ht₀
  obtain ⟨z,hz,cut⟩ := ht
  intro K hk
  have kp := zero_lt_one.trans_le hk
  have k := congrArg (fun A : H →L[ℂ] H => A Ω) (hc t ht₀ K K kp le_rfl)
  simp only [ContinuousLinearMap.mul_apply,S.cut_ground hg kp.le] at k
  refine (heat_low_vector (Real.exp_pos _).le kp.le _ k).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [← cut K hk]
  exact ((S.cut K).le_opNorm z).trans
    ((mul_le_of_le_one_left (norm_nonneg z) (S.cut_band K).contraction).trans hz)

#print axioms XuGap.EnergyUnits.heatInverse_norm
#print axioms XuGap.EnergyUnits.heatInverse_bdd
#print axioms XuGap.EnergyUnits.heat_undo
#print axioms XuGap.EnergyUnits.heat_low_vector
#print axioms XuGap.EnergyUnits.heat_vacuum_bound

end EnergyUnits
end XuGap
