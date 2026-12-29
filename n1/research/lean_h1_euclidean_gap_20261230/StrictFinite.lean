import EdgeReading
import EffectiveMass

/-!
# A vanishing endpoint excludes equality at finite time
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]


variable {S : JointSpectrum H} {v : H} {e : ℝ}

theorem JointSpectrum.edgeReading_step (S : JointSpectrum H) (e : ℝ) (v : H) (n : ℕ)
    (hn : 0 < S.evenReading v n) :
    S.edgeReading e v (n+1) =
      S.edgeReading e v n * (Real.exp e ^ 2 * S.readRatio v n) := by
  change Real.exp e ^ ((n+1+1)+(n+1+1)) * S.evenReading v (n+1) =
    Real.exp e ^ ((n+1)+(n+1)) * S.evenReading v n *
      (Real.exp e ^ 2 * (S.evenReading v (n+1) / S.evenReading v n))
  rw [show n+1+1+(n+1+1)=(n+1+(n+1))+2 by omega, pow_add _ _ 2]
  field_simp
  ring

theorem JointSpectrum.strict_finite_mass (hv : v ∈ S.bottomProbes)
    (pos : 0 < ‖S.buffer - S.cut 0‖)
    (vanish : Tendsto (S.edgeReading e v) atTop (𝓝 0)) (n : ℕ) :
    e < S.effectiveMass v n := by
  have h := JointSpectrum.probe_active hv pos
  have hp (m : ℕ) : 0 < S.edgeReading e v m :=
    mul_pos (pow_pos (Real.exp_pos _) _) (S.reading_pos v h m)
  by_contra! bad
  have step (j : ℕ) (hj : n ≤ j) : S.edgeReading e v j ≤ S.edgeReading e v (j+1) := by
    rw [S.edgeReading_step e v j (S.reading_pos v h _)]
    apply le_mul_of_one_le_right (hp _).le
    have mass := (JointSpectrum.mass_antitone hv pos hj).trans bad
    rw [effectiveMass] at mass
    rw [← Real.exp_nat_mul,← Real.exp_log (JointSpectrum.ratio_pos hv pos j),
      ← Real.exp_add, Real.one_le_exp_iff]
    norm_num
    linarith
  have lower (m : ℕ) (hm : n ≤ m) : S.edgeReading e v n ≤ S.edgeReading e v m := by
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans (step i hi)
  exact not_le.mpr (hp n) (ge_of_tendsto vanish
    ((eventually_ge_atTop n).mono fun i hi => lower i hi))

#print axioms XuGap.JointSpectrum.edgeReading_step
#print axioms XuGap.JointSpectrum.strict_finite_mass
end XuGap
