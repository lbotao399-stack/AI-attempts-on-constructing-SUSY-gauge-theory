import KernelJets.Log

/-! Construct the owner motion used by the integral estimate from physical rows. The remaining profile and paired-window bounds are local, and are required only on the compulsory list. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths Filter Topology WickJets
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal ContDiff
variable {Y Seed F B C K A H Fr De Tag Pr : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
    {ι : Type} [Fintype ι] [DecidableEq ι]
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E} {N : ℕ}
    (V : E → ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
    {D : ℝ}
variable {P L : ℝ} (hd : 0 ≤ D) (weight : ∀ h, ‖G1.w h‖ ≤ 1)
    (phys : ∀ᶠ w in 𝓝 u, ∀ (z : chart) h,
      Physical N w D P (Real.sqrt (energy z.val)) (fun a => (V a).rows z.val h))
    (cur : ∀ᶠ w in 𝓝 u, ∀ (z : chart) h i, priced N w D (P*Real.sqrt (energy z.val))
      (fun a => (V a).cur z.val h i))
    (mean : ∀ᶠ w in 𝓝 u, ∀ (z : chart) h i, priced N w D (P*Real.sqrt (energy z.val))
      (fun a => (V a).mean z.val h i))
variable {γ : Type} {rat : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (meas : ∀ w, MeasuredOwners (V w) chart rat score)
    (o : RealizedOwners G1 (V u) β c t chart) (large : rawRate D P β ≤ L)
    (fixedScale : ∀ z ∈ chart, ∀ w, (V w).sg z = (V u).sg z)
    (fixedTags : ∀ z ∈ chart, ∀ w i, (V w).likelihood z i = (V u).likelihood z i)
    (det : ∀ i, Sum.inr (.inl i) ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors →
      Exponent N u L (fun (z : chart) w => (V w).detLog z.val i))
    (profiles : ∀ i, Sum.inr (.inr (.inr i)) ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors →
      ∀ᶠ w in 𝓝 u, ∀ z : chart, priced N w L 1 (fun a => (V a).profile z.val i))

omit [DecidableEq ι] in
include hd phys cur mean meas o large fixedScale fixedTags det profiles in
theorem native_motion : OwnerMotion G1 V N u β chart L := by
  have q := speed_nn hd
  have h : 0 ≤ L := le_trans (by unfold rawRate; positivity) large
  refine ⟨h,fixedScale,fixedTags,fun l _ => ?_,det,fun i hi => ?_⟩
  · have hw (i : H) : ‖G1.w i‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (o.weights i),← o.sum]
      exact Finset.single_le_sum (fun j _ => o.weights j) (Finset.mem_univ i)
    have a := physical_exponent G1 V hd hw phys cur mean meas l β
    refine ⟨h,a.smooth,a.measure,?_⟩
    filter_upwards [a.bounds] with w hw' z k lo le
    exact (hw' z k lo le).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.rate large k) (energy_pos _).le)
  · exact unitVariation h (fun w => (meas w).profile i) (profiles i hi)

omit [DecidableEq ι] in
include hd phys cur mean meas o large fixedScale fixedTags det profiles in
theorem native_price (hn : 1 ≤ N) (realPart : 0 < β.re) :
    Variation N u (ownerRate G1 N L) (fun _ => ownerProduct G1 β c t)
      (fun (z : chart) w => mandatory G1 (V w) β z.val) :=
  compulsory G1 V (native_motion G1 V hd phys cur mean meas o large fixedScale fixedTags det profiles)
    hn o (meas u) realPart

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.native_motion
#print axioms XuGap.KernelJets.native_price
