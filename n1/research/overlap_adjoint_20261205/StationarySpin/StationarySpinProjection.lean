import StationarySpinRows

/-!
# Projections and ordinary rows at a common rate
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

open XuGap.ActualNativePhysicalSignSize (torusWeight_symm torusWeight_diagonal)

theorem stationary_step (n : ℕ) [NeZero n] (ha : 0 ≤ a) : StepWeight (stationaryWeight n a) :=
  ⟨fun i j => torusWeight_ge n a ha i.1 j.1,fun i => torusWeight_diagonal n a i.1,
    fun i j l => torusWeight_triangle n a ha i.1 j.1 l.1⟩

theorem stationary_legs {f : Site n → ℝ} (h : Height n a f) :
    Legs (stationaryWeight n a) (legSite f) (legSite f) := by
  have ht (i j : FullIndex n) : legSite f i ≤ stationaryWeight n a i j * legSite f j := by
    rw [stationaryWeight,torusWeight,legSite,legSite,←Real.exp_add]
    exact Real.exp_le_exp.mpr (h.move _ _)
  refine ⟨fun _ _ => (Real.exp_pos _).le,fun _ => (Real.exp_pos _).le,
    fun _ => (Real.exp_pos _).le,ht,?_⟩
  intro i j
  rw [mul_comm,stationaryWeight,torusWeight_symm]
  exact ht j i

theorem Both.at_rate (h : Both (fullWeight n) X M) (hl : a ≤ nativeRate) :
    Both (stationaryWeight n a) X M :=
  h.weaken (fun _ _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)))

theorem projected_bound {H : Matrix (FullIndex n) (FullIndex n) ℂ}
    (h : Both (stationaryWeight n a) X M)
    (hP : Both (fullWeight n) H projectionSize ∧ Both (fullWeight n) (1-H) projectionSize)
    (ha : 0 ≤ a) (hl : a ≤ nativeRate) (hm : 0 ≤ M) :
    Both (stationaryWeight n a) (graphC H X) (projectionSize^2*M) := by
  have hw := stationary_step n ha
  have hp := projectionSize_nonneg
  have h1 := (hP.2.at_rate hl).mul h hp hm hw.pos hw.pos hw.pos hw.tri
  apply (h1.mul (hP.1.at_rate hl) (by positivity) hp hw.pos hw.pos hw.pos hw.tri).mono
  exact le_of_eq (by ring)

theorem turn_graph (H X : Matrix (FullIndex n) (FullIndex n) ℂ) {u : FullIndex n → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) :
    turn u u (graphC H X) = graphC (turn u u H) (turn u u X) := by
  rw [graphC,turn_mul u u hu,turn_mul u u hu,turn_sub,turn_one hu,graphC]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.stationary_step
#print axioms XuGap.MagneticGrid.SignedCell.stationary_legs
#print axioms XuGap.MagneticGrid.SignedCell.Both.at_rate
#print axioms XuGap.MagneticGrid.SignedCell.projected_bound
#print axioms XuGap.MagneticGrid.SignedCell.turn_graph

/-!
# Two projector variations and one actual row variation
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

def projectedChange (M : ℝ) := 2 * projectionSize * (projectionSize + projectionChange) * M

theorem projectedChange_nonneg (hm : 0 ≤ M) : 0 ≤ projectedChange M := by
  have hp := projectionSize_nonneg
  have hq := projectionChange_nonneg
  unfold projectedChange
  positivity

theorem projected_change {H K : Matrix (FullIndex n) (FullIndex n) ℂ}
    {f : Site n → ℝ} (hf : Height n a f) (ha : 0 ≤ a) (hl : a ≤ nativeRate) (hm : 0 ≤ M)
    (hx : Both (stationaryWeight n a) X M) (hy : Both (stationaryWeight n a) Y M)
    (h : Both (fullWeight n) H projectionSize ∧ Both (fullWeight n) (1-H) projectionSize)
    (h' : Both (fullWeight n) K projectionSize)
    (dx : Both (legWeight (legSite f) (legSite f)) (X-Y) (2*M))
    (dh : Both (legWeight (legSite f) (legSite f)) (H-K) projectionChange) :
    Both (legWeight (legSite f) (legSite f)) (graphC H X - graphC K Y) (projectedChange M) := by
  have hp := projectionSize_nonneg
  have hq := projectionChange_nonneg
  have hw := stationary_step n ha
  have hu := stationary_legs hf
  have dc : Both (legWeight (legSite f) (legSite f)) ((1-H)-(1-K)) projectionChange := by
    rw [show (1-H)-(1-K) = -(H-K) by abel]
    exact dh.neg
  have h1 := (h.2.at_rate hl).mul hx hp hm hw.pos hw.pos hw.pos hw.tri
  have d1 := (h.2.at_rate hl).change_mul hy dc dx hu hu hp hm hq (by positivity)
  apply (h1.change_mul (h'.at_rate hl) d1 dh hu hu (by positivity) hp (by positivity) hq).mono
  exact le_of_eq (by unfold projectedChange; ring)

variable {p : RowInput n}

theorem RowInput.paid.graph_bound (h : p.paid α M) (ap : Fin 4 → Bool) (k : ℕ)
    (hA : loops A ε) (hp : 0 ≤ α) (hm : 0 ≤ M) (hn : Real.exp (-(α/2)*n) ≤ ε)
    (ha : 0 ≤ a) (hr : a ≤ α/8) (hl : a ≤ nativeRate)
    (hd : 0 ≤ δ) (hu : loops A δ) (hs : loss δ ≤ 1/2) :
    Both (stationaryWeight n a) (p.graph A ap k) (projectionSize^2*(M*ε)) :=
  projected_bound (h.bound ap hA hp hn ha hr) (occupied_size (signs_unit ap) k hd hu hs)
    ha hl (mul_nonneg hm ((Real.exp_pos _).le.trans hn))

theorem RowInput.paid.graph_change (h : p.paid α M) (ap aq : Fin 4 → Bool) (k : ℕ)
    (hA : loops A ε) (hp : 0 ≤ α) (hm : 0 ≤ M) (hn : Real.exp (-(α/2)*n) ≤ ε)
    (ha : 0 ≤ a) (hr : a ≤ α/8) (hl : a ≤ nativeRate)
    (hd : 0 ≤ δ) (hu : loops A δ) (hs : loss δ ≤ 1/2) (c : Site n) :
    let f := ballHeight a (n/2) c
    let u := turnSite (rootFrame (signs ap) (signs aq) c)
    Both (legWeight (legSite f) (legSite f))
      (turn u u (p.graph A ap k)-p.graph A aq k) (projectedChange (M*ε)) := by
  intro f u
  have hf := ballHeight_height ha ((n:ℝ)/2) c
  have h₁ := signs_unit ap
  have h₂ := signs_unit aq
  have v := rootFrame_norm h₁ h₂ c
  have hv : ∀ i, ‖u i‖ = 1 := fun i => v i.1
  have dP := signed_occupied_change h₁ h₂ k hf ha hl v
    (rootFrame_edges h₁ h₂ ha c (nativeU A)) hd hu hu hs
  have h1 := occupied_size h₁ k hd hu hs
  have h2 := occupied_size h₂ k hd hu hs
  have he := h1.2.turn hv hv
  rw [turn_sub,turn_one hv] at he
  rw [graph,turn_graph _ _ hv,graph]
  exact projected_change hf ha hl (mul_nonneg hm ((Real.exp_pos _).le.trans hn))
    ((h.bound ap hA hp hn ha hr).turn hv hv) (h.bound aq hA hp hn ha hr)
    ⟨h1.1.turn hv hv,he⟩ h2.1 (h.change ap aq hA hp hn ha hr c) dP

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.projectedChange
#print axioms XuGap.MagneticGrid.SignedCell.projectedChange_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.projected_change
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.paid.graph_bound
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.paid.graph_change
