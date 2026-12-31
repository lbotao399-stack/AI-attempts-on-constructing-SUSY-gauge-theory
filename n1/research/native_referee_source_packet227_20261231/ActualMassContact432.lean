import ActualPhysicalWardResidual432
import ActualSelectedExperiment432

/-! Original Vacuum(19) on the exact physical current, with the
cutoff-dependent unit current read from the same selected history.
No fixed-limit direction is substituted before taking the limit. -/
namespace ChargeCalibration
open LatticeGap LatticeDag GoT Filter Topology
open scoped BigOperators ComplexConjugate
noncomputable section

def physicalMassWord (tr : Trajectory) (i N : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (u : Plane) (profiles : CalibrationProfile → Test) (ν : Fin 4) : ℂ :=
  expect (tr.β i N) (tr.m i N)
    (physicalCurrentSmear tr i N C t h (conjugatePlane u) ν 3 (profiles (.df ν)) *
     physicalCurrentSmear tr i N C t h u 3 0 (profiles .g))

def physicalMassRead (tr : Trajectory) (i N : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (u : Plane) (profiles : CalibrationProfile → Test) : ℂ :=
  ∑ ν : Fin 4, physicalMassWord tr i N C t h u profiles ν

def massPlaneCoeff (u : Plane) (k : MassIndex) : ℂ :=
  conj (u k.2.1) * u k.2.2

theorem physicalMassWord_eq {tr : Trajectory} {i N : ℕ}
    {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) (hL : 0<L)
    (H : RealCurrentSteps A) (j : ℕ) (hmesh : ∀ s,A.mesh j s=tr.a s)
    (t h : ℝ) (profiles : CalibrationProfile → Test) (ν : Fin 4)
    (h1 : (1 : ConfigObs tr i N) ∈ Compact.Good (tr.size i N)) :
    physicalMassWord tr i N (A.full j) t h (A.u j) profiles ν =
      ∑ k : Fin 2, ∑ l : Fin 2,
        conj (A.u j k)*A.u j l *
        qRefWordRead tr i N 0 (A.full j) t h profiles (massWord (ν,k,l)) := by
  unfold physicalMassWord
  rw [reflectedCurrent_eq_qCombination A hL H j hmesh (Nat.zero_le N) t h ν 3 profiles (.df ν),
    physicalCurrent_eq_qCombination A hL j hmesh (Nat.zero_le N) t h 3 0 profiles .g]
  rw [← mul_one ((conj (A.coeff j 0 0) • qRefSlotField tr i N 0 (A.full j) t h profiles ⟨.current .S ν 3,.df ν⟩ +
                  conj (A.coeff j 0 1) • qRefSlotField tr i N 0 (A.full j) t h profiles ⟨.current .T ν 3,.df ν⟩) *
                 (A.coeff j 0 0 • qRefSlotField tr i N 0 (A.full j) t h profiles ⟨.current .S 3 0,.g⟩ +
                  A.coeff j 0 1 • qRefSlotField tr i N 0 (A.full j) t h profiles ⟨.current .T 3 0,.g⟩)),
    expect_two_current_expand _ _ _ _ _ _ _ _ _ _ _
      (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
      (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
      (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
      (qRefSlotField_good_actual _ _ _ _ _ _ _ _) h1]
  simp [Fin.sum_univ_two,ActualRestrictedCurrent.coeff,qRefWordRead,massWord,kindIndex]

theorem physicalMassRead_eq {tr : Trajectory} {i N : ℕ}
    {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) (hL : 0<L)
    (H : RealCurrentSteps A) (j : ℕ) (hmesh : ∀ s,A.mesh j s=tr.a s)
    (t h : ℝ) (profiles : CalibrationProfile → Test)
    (h1 : (1 : ConfigObs tr i N) ∈ Compact.Good (tr.size i N)) :
    physicalMassRead tr i N (A.full j) t h (A.u j) profiles =
      ∑ k : MassIndex, massPlaneCoeff (A.u j) k *
        qRefWordRead tr i N 0 (A.full j) t h profiles (massWord k) := by
  unfold physicalMassRead
  simp_rw [physicalMassWord_eq A hL H j hmesh t h profiles _ h1]
  simp [MassIndex,Fintype.sum_prod_type,massPlaneCoeff]

/-- Every fixed finite word in the literal mass template has a
selected limit. Thus a moving physical unit direction and the
fixed selected direction give the same limit. This requires
neither uniform convergence over unbounded labels nor a refit. -/
theorem mass_contact_freeze {u : ℕ → Plane} {u₀ : Plane}
    {f : ℕ → MassIndex → ℂ} {v : MassIndex → ℂ} {m z : ℂ}
    (hu : ∀ a, Tendsto (fun j => u j a) atTop (𝓝 (u₀ a)))
    (hv : ∀ k, Tendsto (fun j => f j k) atTop (𝓝 (v k)))
    (h : Tendsto (fun j => ∑ k, massPlaneCoeff (u j) k * f j k)
      atTop (𝓝 (m*z))) :
    Tendsto (fun j => ∑ k, massPlaneCoeff u₀ k * f j k)
      atTop (𝓝 (m*z)) := by
  have hmove : Tendsto (fun j => ∑ k, massPlaneCoeff (u j) k * f j k)
      atTop (𝓝 (∑ k, massPlaneCoeff u₀ k * v k)) := by
    apply tendsto_finset_sum
    intro k _
    exact (((Complex.continuous_conj.tendsto _).comp (hu k.2.1)).mul
      (hu k.2.2)).mul (hv k)
  have he := tendsto_nhds_unique hmove h
  rw [← he]
  exact tendsto_finset_sum _ fun k _ => tendsto_const_nhds.mul (hv k)

end
end ChargeCalibration

#print axioms ChargeCalibration.physicalMassWord_eq
#print axioms ChargeCalibration.physicalMassRead_eq
#print axioms ChargeCalibration.mass_contact_freeze
