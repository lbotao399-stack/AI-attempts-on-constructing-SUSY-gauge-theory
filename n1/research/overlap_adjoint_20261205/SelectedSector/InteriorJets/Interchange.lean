import InteriorJets.LineLaw

/-! Differentiate the integrated contracted readings successively. The uniform bounds need only hold on a neighborhood of the held argument. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open GroupedPaths Guarded
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr J : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype χ]
local instance jetInterSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} (coord : J × χ ↪ ι) (old : Finset J)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k (embed coord old) d x ratio score chart)

open Filter Topology
variable (mo : MeasuredOwners V1 chart ratio score)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (f : chart → E → ℂ) (df : ∀ z, ContDiff ℝ N (f z))
    (mf : ∀ u, Measurable (fun z => f z u))
variable {n : ℕ} (u : E) (v : Fin (n+1) → E) (hv : ∀ i, ‖v i‖ ≤ 1) (hn : n < N)
    (nn : 0 ≤ B₀)
    (bd : ∀ᶠ w in 𝓝 u, ∀ z k, k ≤ N → ‖iteratedFDeriv ℝ k (f z) w‖ ≤ B₀)

include o data mo df mf hv hn nn bd in
theorem interchange :
    HasDerivAt (fun a : ℝ => ∫ z, selected G1 V1 β Q ratio score chart
        (fun y => iteratedFDeriv ℝ n (f y) (u + a • v 0) (Fin.tail v)) z)
      (∫ z, selected G1 V1 β Q ratio score chart
        (fun y => iteratedFDeriv ℝ (n+1) (f y) u v) z) 0 := by
  let w := fun a : ℝ => u + a • v 0
  have w0 : w 0 = u := by simp [w]
  let L := fun (m : ℕ) (h : Fin m → E) (a : ℝ) =>
    selected G1 V1 β Q ratio score chart
      (fun y => iteratedFDeriv ℝ m (f y) (w a) h)
  let scalar := selected G1 V1 β Q ratio score chart (fun _ => 1)
  have one : Integrable scalar :=
    scalar_integrable G1 V1 coord old o data mo _ measurable_const zero_le_one (by simp)
  have hw : Tendsto w (𝓝 0) (𝓝 u) := by
    have h : Continuous w := by unfold w; fun_prop
    exact w0 ▸ h.continuousAt (x := 0)
  let s := {a : ℝ | ∀ z k, k ≤ N → ‖iteratedFDeriv ℝ k (f z) (w a)‖ ≤ B₀}
  have hs : s ∈ 𝓝 0 := hw.eventually bd
  have ht : ∀ i, ‖Fin.tail v i‖ ≤ 1 := fun i => hv i.succ
  have ok (m : ℕ) (hm : m ≤ N) (h : Fin m → E) (bh : ∀ i, ‖h i‖ ≤ 1)
      (a : ℝ) (ha : a ∈ s) : Integrable (L m h a) :=
    scalar_integrable G1 V1 coord old o data mo _ (measured f df mf m hm _ h)
      nn (fun z => (on_unit h bh (f z) _).trans (ha z m hm))
  have h0 := mem_of_mem_nhds hs
  have step := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := L n (Fin.tail v)) (F' := L (n+1) v) hs
    (Filter.eventually_of_mem hs fun a ha =>
      (ok n hn.le (Fin.tail v) ht a ha).aestronglyMeasurable)
    (ok n hn.le (Fin.tail v) ht 0 h0)
    (ok (n+1) hn v hv 0 h0).aestronglyMeasurable
    (bound := fun z => ‖scalar z‖ * B₀)
    (Eventually.of_forall fun z a ha => selected_domination G1 V1 nn _
      (fun y => (on_unit v hv (f y) _).trans (ha y (n+1) hn)) z)
    (one.norm.mul_const _)
    (Eventually.of_forall fun z a _ => selected_derivative G1 V1 f df u v hn z a)
  simpa only [L,w0,w] using step.2

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.interchange
