import KernelJets.Unsplit

/-! Signed derivative family and the simultaneous distinct-event estimate with the original owners, moving marginal and ordered ratios on the same chart. -/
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
variable (v : OwnerMotion G1 V N u β chart D) (hn : 1 ≤ N)
variable {γ : Type} [Fintype γ] (s : Selection γ ι N u)
    (o : RealizedOwners G1 (V u) β c t chart) (m : MeasuredOwners (V u) chart s.center (fun _ => 1))

open Guarded InteriorJets MagneticGrid
variable {J₀ : Type} [Fintype J₀] {Z : chart → E → ι → ℝ}
    {A₀ : E → Matrix ι ι ℝ} {j : chart → J₀ → E → ℝ}
    {g₀ D₀ B₀ R L c₀ H₀ C₀ : ℝ}

variable {T J χ Out : Type} [Fintype χ] [Fintype Out] [DecidableEq J]
    (coord : J × χ ↪ ι) (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    {d₁ H₁ G P : ℝ} (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    (hh : 1 ≤ H₁) (loss : controls χ N d₁ H₁) (hg : 0 ≤ G) (hp : 0 ≤ P)
    {target : Out → chart → ℂ} (ext : Extension N u R L G P target)
    (motion : Motion N u A₀ β ext.argument j g₀ D₀ B₀ R L c₀ H₀ C₀) (dim : ℕ)
    (old : Finset J) {Kc a : ℝ}
    (su : Support s A₀ β Kc a R coord old chart)

include v hn o m pr lo hi hh loss hg hp motion su in
theorem estimate {l : ℕ} (hl : l ≤ N) (dirs : Fin l → E) (unit : ∀ i, ‖dirs i‖ ≤ 1) (μ : ℝ) :
    (∀ p y, Integrable (reading (A₀ u)⁻¹ β (branch coord blocked g ext (generated G1 V s A₀ β ext.argument j g₀ dim) d₁ p y) u dirs)) ∧
    (∑ p, ENNReal.ofReal (Real.exp (μ*((fresh g old p).card:ℝ))) *
      ∑ y, ∫⁻ z, ENNReal.ofReal ‖reading (A₀ u)⁻¹ β (branch coord blocked g ext (generated G1 V s A₀ β ext.argument j g₀ dim) d₁ p y) u dirs z‖) ≤
      ENNReal.ofReal (Real.exp (factor (Fintype.card χ) Kc a R μ * (guards g \ old).card)) *
        integralPrice β Kc 2 a R 1 l (embed coord old) s.x
          ((4*(H₁*L)*(∑ i, ((g i).guards.length:ℝ))+((jacRate (Fintype.card J₀) N c₀ H₀ C₀ + rate (Fintype.card ι) N β D₀ B₀ L R +
        ownerRate G1 N D + s.rate R L) + G))^l * (ownerProduct G1 β c t * P)) := by
  exact ⟨term coord blocked g pr lo hi motion.hl hh loss hg hp ext
      (generated_price G1 V v hn s o m motion dim) old (assemble motion s coord old su)
      m.domain (ownerProduct_nn G1) (fun _ => le_rfl) hl dirs unit,
    moving_bound coord blocked g pr lo hi motion.hl hh loss hg hp ext
      (generated_price G1 V v hn s o m motion dim) old (assemble motion s coord old su)
      m.domain (ownerProduct_nn G1) (fun _ => le_rfl) hl dirs unit μ⟩

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.estimate
