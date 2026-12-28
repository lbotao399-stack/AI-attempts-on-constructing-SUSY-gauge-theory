import XuGap.InteriorTransport
import XuGap.ConeBand

/-!
# Full transfer bands from the joint spectral cells
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H) {Ω : H} (hΩ : S.cut 0 Ω = Ω)

theorem JointSpectrum.shiftTransfer {E : ℝ} (he : 0 ≤ E) (Y : H →L[ℂ] H) :
    ∃ b : TransferBand E (fun x => S.fullShift E x Y), b.shift = S.fullShift E := by
  have h := S.transfers Y he (zero_le_one : (0:ℝ) ≤ 1)
  have e : S.moving Y E 1 = fun x => S.fullShift E x Y := by
    funext x
    rw [S.fullShift_apply he,JointSpectrum.moving,one_smul]
  rw [one_mul,e] at h
  obtain ⟨b⟩ := h
  exact ⟨⟨b.waves,b.size,b.M,b.bounded,b.limit,S.fullShift E,S.fullShift_norm E,
    fun x y => S.fullShift_motion he x y Y⟩,rfl⟩

theorem JointSpectrum.carries (Y : ℝ → H →L[ℂ] H) :
    (S.shellMotion hΩ).Carries (fun E x => S.fullShift E x (Y E)) := by
  intro E he _
  exact ⟨(S.shellMotion hΩ).regular E _,S.shiftTransfer he.le _⟩

theorem JointSpectrum.outerBands (Y : ℝ → H →L[ℂ] H)
    (h : ∀ E, 0 < E → E ≤ 1/8 → compressed (S.cut E) (Y E) = Y E) :
    OuterBands (S.shellMotion hΩ) Y := by
  refine ⟨S.carries hΩ Y,fun E he hu => ?_⟩
  change S.fullShift E 0 (Y E) = Y E
  rw [S.fullShift_apply he.le,S.transport_zero,h E he hu]

theorem offsetPhase_flip (k x : Momentum) :
    offsetPhase (pauliFlip k) x = offsetPhase k (pauliFlip x) := by
  have h := pauliFlip.inner_map_map (pauliFlip x) k
  rw [pauliFlip_twice] at h
  rw [offsetPhase,offsetPhase,h]

def FiniteWaves.pauli (W : FiniteWaves Momentum (H →L[ℂ] H)) :
    FiniteWaves Momentum (H →L[ℂ] H) where
  size := W.size
  freq n i := pauliFlip (W.freq n i)
  coeff := W.coeff

theorem FiniteWaves.pauli_eval (W : FiniteWaves Momentum (H →L[ℂ] H)) (n : ℕ) (x : Momentum) :
    W.pauli.eval n (fun k => offsetPhase k x) =
      W.eval n (fun k => offsetPhase k (pauliFlip x)) := by
  simp only [FiniteWaves.eval,FiniteWaves.pauli,offsetPhase_flip]

theorem ShellTranslations.reflect_carries {P : ℝ → H →L[ℂ] H}
    {T : ShellTranslations P Ω} {Y : ℝ → Momentum → H →L[ℂ] H} (h : T.Carries Y) :
    T.reflect.Carries (fun E x => Y E (pauliFlip x)) := by
  intro E he hu
  obtain ⟨a,b,hb⟩ := h E he hu
  obtain ⟨K,hK⟩ := a.bdd
  refine ⟨⟨a.cont.comp pauliFlip.continuous,K,fun x => hK _⟩,
    ⟨b.waves.pauli,?_,b.M,?_,?_,fun x => b.shift (pauliFlip x),
      fun x => b.norm _,?_⟩,?_⟩
  · intro n i
    change ‖pauliFlip (b.waves.freq n i)‖ ≤ _
    rw [pauliFlip.norm_map]
    exact b.size n i
  · intro n x
    rw [FiniteWaves.pauli_eval]
    exact b.bounded _ _
  · intro x
    simp only [FiniteWaves.pauli_eval]
    exact b.limit _
  · intro x y
    simp only [map_add,b.cov]
  · change (fun x => b.shift (pauliFlip x)) = (fun x => T.shift E (pauliFlip x))
    rw [hb]

#print axioms XuGap.JointSpectrum.shiftTransfer
#print axioms XuGap.JointSpectrum.carries
#print axioms XuGap.JointSpectrum.outerBands
#print axioms XuGap.offsetPhase_flip
#print axioms XuGap.FiniteWaves.pauli_eval
#print axioms XuGap.ShellTranslations.reflect_carries

end XuGap
