import StationarySpinAverage

/-!
# The two ordered coefficient families of one blocking step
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
variable {σ : HistoryScale} {t : Blocking}

structure RowInput (n : ℕ) [NeZero n] where
  rows : FineRows n
  linear : RowLifts n rows.first.Label
  quadratic : RowLifts n rows.second.Label

def RowInput.shortest (p : FineRows n) : RowInput n :=
  ⟨p,shortestLifts _ _,shortestLifts _ _⟩

def RowInput.paid (p : RowInput n) (α M : ℝ) : Prop :=
  ∃ m₁ m₂ : ℝ, rowBudget p.rows.first.terms α m₁ ∧ rowBudget p.rows.second.terms α m₂ ∧ m₁+m₂ ≤ M

def RowInput.read (p : RowInput n) (A : Config n) (χ : Fin 4 → ℂ) :=
  signedRows p.linear χ p.rows.first.terms A + signedRows p.quadratic χ p.rows.second.terms A

def RowInput.graph (p : RowInput n) (A : Config n) (ap : Fin 4 → Bool) (k : ℕ) :=
  graphC (occupied (signs ap) (signs_unit ap) k A) (spinAverage (p.read A (signs ap)))

theorem RowInput.periodic (p : RowInput n) (A : Config n) :
    p.read A 1 = periodicGraph p.rows.first.terms A + periodicGraph p.rows.second.terms A := by
  rw [read,signedRows_one,signedRows_one]

theorem RowInput.real (p : RowInput n) (ap : Fin 4 → Bool) (k : ℕ)
    (hd : 0 ≤ δ) (hA : loops A δ) (hs : loss δ < 1) : nativeReal (p.graph A ap k) :=
  averaged_graph_real ap k hd hA hs _

theorem RowInput.unchanged (p : RowInput n) (ap : Fin 4 → Bool) (k : ℕ)
    (hd : 0 ≤ δ) (hA : loops A δ) (hs : loss δ < 1)
    (h : nativeReal (graphC (occupied (signs ap) (signs_unit ap) k A) (p.read A (signs ap)))) :
    p.graph A ap k = graphC (occupied (signs ap) (signs_unit ap) k A) (p.read A (signs ap)) :=
  averaged_graph_fixed ap k hd hA hs h

theorem RowInput.initial (p : RowInput n) (h : p.rows = FineRows.start n)
    (A : Config n) (ap : Fin 4 → Bool) (k : ℕ) : p.graph A ap k = 0 := by
  have ht : p.read A (signs ap) = 0 := by
    rcases p with ⟨q,l,r⟩
    change q = _ at h
    subst q
    ext i j
    simp [read,signedRows,FineRows.start,GraphPart.start]
  have h0 : spinAverage (0 : Matrix (FullIndex n) (FullIndex n) ℂ) = 0 := by
    ext i j
    simp [spinAverage]
  rw [graph,ht,h0,graphC,mul_zero,zero_mul]

theorem RowInput.paid_terminal (p : RowInput n) (e : t.accepts σ) (b : t.side t.depth = n)
    (h : p.rows = t.rowsAt b) :
    p.paid σ.provider.a σ.provider.ceiling := by
  subst n
  unfold paid
  rw [h]
  exact ⟨_,_,t.first_budget e,t.second_budget e,σ.provider.terminal_le t e⟩

theorem provider_nonneg (σ : HistoryScale) : 0 ≤ σ.provider.ceiling := by
  unfold ActualStationaryHistoryProvider948.OriginalHistory.ceiling
  have h1 := σ.provider.hB1
  have h2 := σ.provider.hB2
  positivity

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.RowInput
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.shortest
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.paid
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.read
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.graph
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.periodic
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.real
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.unchanged
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.initial
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.paid_terminal
#print axioms XuGap.MagneticGrid.SignedCell.provider_nonneg

/-!
# Bounds for the actual signed rows and their spin-average difference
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
variable {σ : HistoryScale} {t : Blocking}

variable {p : RowInput n}

theorem RowInput.paid.bound (h : p.paid α M) (ap : Fin 4 → Bool) (hA : loops A ε)
    (hp : 0 ≤ α) (hn : Real.exp (-(α/2)*n) ≤ ε) (ha : 0 ≤ a) (hr : a ≤ α/8) :
    Both (stationaryWeight n a) (spinAverage (p.read A (signs ap))) (M*ε) := by
  obtain ⟨s,t,h₁,h₂,hm⟩ := h
  have hε : 0 ≤ ε := (Real.exp_pos _).le.trans hn
  have hw (i j : FullIndex n) : 0 ≤ stationaryWeight n a i j := (Real.exp_pos _).le
  have h1 := signedRows_bound p.linear (by decide) h₁ (signs_unit ap) hA hp hn ha hr
  have h2 := signedRows_bound p.quadratic (by decide) h₂ (signs_unit ap) hA hp hn ha hr
  apply ((h1.add h2 hw).average hw (by intros; rfl)).mono
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right hm hε

theorem RowInput.paid.change (h : p.paid α M) (ap aq : Fin 4 → Bool) (hA : loops A ε)
    (hp : 0 ≤ α) (hn : Real.exp (-(α/2)*n) ≤ ε) (ha : 0 ≤ a) (hr : a ≤ α/8) (c : Site n) :
    let f := ballHeight a (n/2) c
    let u := turnSite (rootFrame (signs ap) (signs aq) c)
    Both (legWeight (legSite f) (legSite f))
      (turn u u (spinAverage (p.read A (signs ap))) - spinAverage (p.read A (signs aq)))
      (2*(M*ε)) := by
  intro f u
  obtain ⟨s,t,h₁,h₂,hm⟩ := h
  have hε : 0 ≤ ε := (Real.exp_pos _).le.trans hn
  have hp1 := signedRows_change p.linear (by decide) h₁ (signs_unit ap) (signs_unit aq) hA hp hn ha hr c
  have hp2 := signedRows_change p.quadratic (by decide) h₂ (signs_unit ap) (signs_unit aq) hA hp hn ha hr c
  have hw (i j : FullIndex n) : 0 ≤ legWeight (legSite f) (legSite f) i j :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have d : Both (legWeight (legSite f) (legSite f))
      (turn u u (p.read A (signs ap))-p.read A (signs aq)) (2*(M*ε)) := by
    rw [read,turn_add,read,add_sub_add_comm]
    apply (hp1.add hp2 hw).mono
    linarith only [mul_le_mul_of_nonneg_right hm hε]
  have g := d.average hw (by intros; rfl)
  rw [average_change] at g
  exact g

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.RowInput.paid.bound
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.paid.change
