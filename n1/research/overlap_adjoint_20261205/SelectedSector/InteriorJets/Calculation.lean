import InteriorJets.Extension

/-! One signed integral theorem gives the derivative recursion, recovery and simultaneous-event bound. The choice of the numerical profile bound precedes the geometry. -/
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
variable {Y Seed F B C K A H Fr De Tag Pr Out J : Type} [Fintype Out] [DecidableEq J]
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype χ]
local instance jetCalcSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} (coord : J × χ ↪ ι) (old U : Finset J)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k (embed coord old) d x ratio score chart)

open Filter Topology
variable (mo : MeasuredOwners V1 chart ratio score)
    {T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N n : ℕ}
    (blocked : Seed → Finset T) (g : Fin n → Record T J)
    {d₁ : ℝ} (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    {D₁ H₁ C₁ P : ℝ} (hd : 0 ≤ D₁) (hh : 1 ≤ H₁)
    (loss : controls χ N d₁ H₁) (hc : 0 ≤ C₁) (hp : 0 ≤ P)
    {u : E} {target : Out → chart → ℂ} (ext : Extension N u R D₁ C₁ P target)
    {m : ℕ} (hm : m ≤ N) (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)

include o data mo pr lo hi hd hh loss hc hp hm hv in
theorem calculation (μ : ℝ) :
    let Fv := fun (i : ℕ) (w : E) (dirs : Fin i → E) p y =>
      selected G1 V1 β Q ratio score chart
        (entry coord blocked g ext.argument w ext.value dirs R d₁ p y)
    (∀ (i : ℕ) (_ : i < N) (dirs : Fin (i+1) → E), (∀ j, ‖dirs j‖ ≤ 1) →
      ∀ p y, HasDerivAt (fun a : ℝ => ∫ z, Fv i (u + a • dirs 0) (Fin.tail dirs) p y z)
        (∫ z, Fv (i+1) u dirs p y z) 0) ∧
    (∀ p y, Integrable (Fv m u v p y)) ∧
    (∀ y, (∑ p, ∫ z, Fv m u v p y z) = ∫ z, selected G1 V1 β Q ratio score chart
        (fun a => iteratedFDeriv ℝ m (ext.value y a) u v) z) ∧
    (∑ p, ENNReal.ofReal (Real.exp (μ*((fresh g old p).card:ℝ))) *
      ∑ y, ∫⁻ z, ENNReal.ofReal ‖Fv m u v p y z‖) ≤
      ENNReal.ofReal (Real.exp (factor (Fintype.card χ) Kc ac R μ * (guards g \ old).card)) *
        integralPrice β Kc Dc ac R S k (embed coord old) x (ownerProduct G1 β c t *
          ((4*(H₁*D₁)*(∑ i, ((g i).guards.length:ℝ)) + C₁)^m * P)) := by
  intro Fv
  refine ⟨fun i hk dirs hdir p y => ?_,?_,?_,?_⟩
  · exact under G1 V1 coord old o data mo blocked g pr lo hi ext.argument u
      ext.smooth ext.measured ext.value ext.smoothValue ext.measuredValue
      hd hh loss hc hp ext.bounds p y hk dirs hdir
  · exact term_integrable G1 V1 coord old o data mo blocked g pr lo hi ext.argument u
      ext.smooth ext.measured ext.value ext.smoothValue ext.measuredValue
      hm v hv hd hh loss hc hp ext.bounds
  · exact recover G1 V1 coord old o data mo blocked g pr lo hi ext.argument u
      ext.smooth ext.measured ext.value ext.smoothValue ext.measuredValue
      hm v hv hd hh loss hc hp ext.bounds
  · have h := ext.bounds.self_of_nhds
    exact integrated G1 V1 coord old o data mo blocked g pr lo hi ext.argument u
      ext.smooth ext.measured ext.center ext.value ext.smoothValue ext.measuredValue
      hm v hv hd hh loss hc hp h.1 h.2 μ

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.calculation
