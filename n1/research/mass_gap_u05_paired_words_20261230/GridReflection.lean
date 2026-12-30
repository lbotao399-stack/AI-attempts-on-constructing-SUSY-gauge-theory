import PairedWords.GridBound

/-! Return to the specified center after the subtraction has changed. Continuity is needed only for the final scalar. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {z : ScalarMap} {L : Mark → ℂ}

theorem OnGrid.ordinary (g : OnGrid D i μ) (h : Conventions D)
    (hz : ScalarContinuous D i D.G) (hd : 0 < δ)
    (b : Along D i μ δ 𝒰) (hp : Strict tr i μ δ D.G p) (hq : Strict tr i μ δ D.G q) :
    Tendsto (fun N => wordO D.R D.z i N (doubled D μ p q)) 𝒰 (𝓝 (value D i μ 𝒰 p q)) := by
  have hb : PairBound D i μ (delta tr μ) := g.bounds
  have t := (return_pair h hz hb hd hp hq (delta_limit tr μ)).mono_left b.cofinal
  have u := t.add (b.converges hp hq)
  simp only [pairRead,sub_add_cancel,zero_add] at u
  exact u

theorem grid_reflection (h : Conventions D) (hz : ∀ᶠ i in atTop, ScalarContinuous D i D.G)
    (hc : ∀ᶠ i in atTop, ∀ μ, OnGrid D i μ) : ReflectionPositiveO D := by
  filter_upwards [hz,hc] with i hi gi μ δ hd k W hw a η he
  refine recover_positive (fun N => quadratic a (actualMatrix D i N μ W)) ?_ he
  intro 𝒱 hv
  have g := gi μ
  have b : Along D i μ δ 𝒱 := ⟨hv,g.bounds _ hd,g.forms _ hd⟩
  have ht := quadratic_limit (M := fun N => actualMatrix D i N μ W)
    (L := fun x y => value D i μ 𝒱 (W x) (W y))
    (fun x y => g.ordinary h hi hd b (hw x) (hw y)) a
  obtain ⟨t,ht₀,e⟩ := b.finite hw a
  rw [e] at ht
  exact ⟨t,ht₀,ht⟩

theorem recentered_reflection (h : Conventions D) (hc : LargePeriods D) :
    ReflectionPositiveO (exactNotes D) :=
  grid_reflection (exact_conventions h) (Eventually.of_forall (fun i => exact_continuous D i _))
    (hc.mono fun _ hi μ => (hi μ).on_grid.exact)

theorem modified_reflection (h : Conventions (resetScalar D z))
    (hz : ∀ᶠ i in atTop, ScalarContinuous (resetScalar D z) i D.G)
    (hc : LargePeriods D) (ha : ∀ᶠ i in atTop, ∀ μ, ∀ δ : ℝ, 0 < δ → BoundedChange D i μ δ z) :
    ReflectionPositiveO (resetScalar D z) := by
  apply grid_reflection h hz
  filter_upwards [hc,ha] with i hi ai μ
  exact (hi μ).on_grid.adjust (fun δ hd => (ai μ δ hd).compatible)

#print axioms PairedWords.OnGrid.ordinary
#print axioms PairedWords.grid_reflection
#print axioms PairedWords.recentered_reflection
#print axioms PairedWords.modified_reflection

end PairedWords
end
