import StationarySpinEndpoints

/-!
# The spin average preserves both costs, including the comparison in the rooted frame
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignMatrix (FullIndex fullWeight)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.NativeStationaryInheritanceWeight947 (rootedWeight)
open XuGap.ActualStationaryDeckCharacter948 (phase phase_norm)
variable {n k : ℕ} [NeZero n] {A : Config n} {α ε M : ℝ} {Λ : Type*}
variable {χ χ' : Fin 4 → ℂ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}
open XuGap.ActualNativePhysicalSignJ (jMatrix jRev jSign actualSignMatrix_J)
open XuGap.ActualMagneticGraphProjector (graphC)
variable {ap aq : Fin 4 → Bool} {X Y : Matrix (FullIndex n) (FullIndex n) ℂ}

theorem signs_unit (ap : Fin 4 → Bool) (i : Fin 4) : ‖signs ap i‖ = 1 := by
  unfold signs
  split <;> simp

omit [NeZero n] in
theorem phase_signs_real (ap : Fin 4 → Bool) (x : Site n) (r : Index) :
    star (phase (signs ap) x r) = phase (signs ap) x r := by
  have t (i : Fin 4) : star (signs ap i) = signs ap i := by unfold signs; split <;> simp
  simp [phase,star_zpow,t]

theorem rootFrame_real (ap aq : Fin 4 → Bool) (c x : Site n) :
    star (rootFrame (signs ap) (signs aq) c x) = rootFrame (signs ap) (signs aq) c x := by
  simp [rootFrame,phase_signs_real,StarMul.star_mul,mul_comm]

theorem average_change (ap aq : Fin 4 → Bool) (c : Site n)
    (X Y : Matrix (FullIndex n) (FullIndex n) ℂ) :
    let u := turnSite (rootFrame (signs ap) (signs aq) c)
    spinAverage (turn u u X-Y) = turn u u (spinAverage X)-spinAverage Y := by
  intro u
  ext i j
  simp only [spinAverage,Matrix.sub_apply,turn,Matrix.of_apply,star_sub,StarMul.star_mul,
    u,turnSite,jRev,rootFrame_real]
  ring

theorem Both.average {w : FullIndex n → FullIndex n → ℝ} (h : Both w X M)
    (hw : ∀ i j, 0 ≤ w i j) (he : ∀ i j, w (jRev i) (jRev j) = w i j) :
    Both w (spinAverage X) M := by
  have p (i j) : w i j * ‖spinAverage X i j‖ ≤
      (w i j * ‖X i j‖ + w (jRev i) (jRev j) * ‖X (jRev i) (jRev j)‖)/2 := by
    refine (mul_le_mul_of_nonneg_left (average_norm (G:=X) i j) (hw i j)).trans_eq ?_
    rw [he,←mul_div_assoc,mul_add]
  have hr := h.relabel (revSlots n)
  constructor
  · intro i
    refine (Finset.sum_le_sum fun j _ => p i j).trans ?_
    rw [←Finset.sum_div,Finset.sum_add_distrib]
    have q : ∑ j, w (jRev i) (jRev j) * ‖X (jRev i) (jRev j)‖ ≤ M := hr.1 i
    linarith only [h.1 i,q]
  · intro j
    refine (Finset.sum_le_sum fun i _ => p i j).trans ?_
    rw [←Finset.sum_div,Finset.sum_add_distrib]
    have q : ∑ i, w (jRev i) (jRev j) * ‖X (jRev i) (jRev j)‖ ≤ M := hr.2 j
    linarith only [h.2 j,q]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.signs_unit
#print axioms XuGap.MagneticGrid.SignedCell.phase_signs_real
#print axioms XuGap.MagneticGrid.SignedCell.rootFrame_real
#print axioms XuGap.MagneticGrid.SignedCell.average_change
#print axioms XuGap.MagneticGrid.SignedCell.Both.average

/-!
# Quaternionic reality at the signed occupied projector
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignMatrix (FullIndex fullWeight)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.NativeStationaryInheritanceWeight947 (rootedWeight)
open XuGap.ActualStationaryDeckCharacter948 (phase phase_norm)
variable {n k : ℕ} [NeZero n] {A : Config n} {α ε M : ℝ} {Λ : Type*}
variable {χ χ' : Fin 4 → ℂ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}
open XuGap.ActualNativePhysicalSignJ (jMatrix jRev jSign actualSignMatrix_J)
open XuGap.ActualMagneticGraphProjector (graphC)
variable {ap aq : Fin 4 → Bool} {X Y : Matrix (FullIndex n) (FullIndex n) ℂ}

open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
open XuGap.ActualNativeQuaternionicGraph
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualNativeSpectralReality
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualNativeSpinColorLift (colorLift)
open XuGap.ActualNativeQColor (COp)

theorem signed_occupied_real (ap : Fin 4 → Bool) (k : ℕ)
    (hd : 0 ≤ δ) (hA : loops A δ) (hs : loss δ < 1) :
    nativeReal (occupied (signs ap) (signs_unit ap) k A) := by
  have hχ := signs_unit ap
  have hr : ∀ x s i j, star (charU (signs ap) (nativeU A) x s i j) =
      charU (signs ap) (nativeU A) x s i j := by
    intro x s i j
    simp [charU,Matrix.smul_apply,smul_eq_mul,phase_signs_real,nativeU_real,StarMul.star_mul,mul_comm]
  have h := char_hermitian (signs ap) hχ k A
  have hw := char_weighted_defect (signs ap) hχ k A δ hd hA
  have hj := actualSignMatrix_J n k _ hr (charU_norm _ hχ _ (native_norm A))
  apply jReal_sub _ _ _ (jReal_one _)
  apply positiveProjection_jReal _ _ h
  exact spectral_sign_reality _ _ h hj _ (loss_nonneg hd) hs
    (fun i => (Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _)
      (torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1)).trans (hw.1 i))

theorem averaged_graph_real (ap : Fin 4 → Bool) (k : ℕ)
    (hd : 0 ≤ δ) (hA : loops A δ) (hs : loss δ < 1) (X : Matrix (FullIndex n) (FullIndex n) ℂ) :
    nativeReal (graphC (occupied (signs ap) (signs_unit ap) k A) (spinAverage X)) :=
  graphC_jReal _ _ _ (signed_occupied_real ap k hd hA hs) (average_real X)

theorem averaged_graph_fixed (ap : Fin 4 → Bool) (k : ℕ)
    (hd : 0 ≤ δ) (hA : loops A δ) (hs : loss δ < 1)
    (hx : nativeReal (graphC (occupied (signs ap) (signs_unit ap) k A) X)) :
    graphC (occupied (signs ap) (signs_unit ap) k A) (spinAverage X) =
      graphC (occupied (signs ap) (signs_unit ap) k A) X := by
  have h : spinAverage X = ActualStationaryGraphReality948.spinAverage X := by
    ext i j
    exact (ActualStationaryGraphReality948.average_entries X i j).symm
  rw [h]
  exact ActualStationaryGraphReality948.average_graph _ _ (signed_occupied_real ap k hd hA hs) hx

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.signed_occupied_real
#print axioms XuGap.MagneticGrid.SignedCell.averaged_graph_real
#print axioms XuGap.MagneticGrid.SignedCell.averaged_graph_fixed
