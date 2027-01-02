import KernelJets.Generated
import KernelJets.MovingIntegral

/-! Pointwise identity in the original normalization, and the signed derivative of the unsplit integrated reading. The same argument controls guards, ratios and kernel. -/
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

omit [Fintype Y] [DecidableEq J] in
include motion in
theorem central (y : Out) (z : ι → ℝ) (dirs : Fin 0 → E) :
    reading (A₀ u)⁻¹ β (whole ext (generated G1 V s A₀ β ext.argument j g₀ dim) y) u dirs z =
      originalJoinedDensity944 (A₀ u)⁻¹ β z *
        selectedPayload G1 (V u) β s.center (fun _ => 1) chart target y z := by
  classical
  by_cases hz : z ∈ chart
  · simp only [reading,GroupedPaths.clipped,dif_pos hz,iteratedFDeriv_zero_apply,whole,
      original_center G1 V s motion dim,ext.original,mandatory,selectedPayload,
      originalFullSelectedActualPayload851,mul_one]
  simp [reading,GroupedPaths.clipped,selectedPayload,originalFullSelectedActualPayload851,hz]

omit [DecidableEq J] in
include v hn o m pr lo hi hh loss hg hp motion su in
theorem signed_return {l : ℕ} (hl : l ≤ N) (dirs : Fin l → E)
    (unit : ∀ i, ‖dirs i‖ ≤ 1) (y : Out) :
    (∑ p, ∫ z, reading (A₀ u)⁻¹ β (branch coord blocked g ext (generated G1 V s A₀ β ext.argument j g₀ dim) d₁ p y) u dirs z) =
      ∫ z, reading (A₀ u)⁻¹ β (whole ext (generated G1 V s A₀ β ext.argument j g₀ dim) y) u dirs z :=
  restore coord blocked g pr lo hi motion.hl hh loss hg hp ext
      (generated_price G1 V v hn s o m motion dim) old (assemble motion s coord old su)
      m.domain (ownerProduct_nn G1) (fun _ => le_rfl) hl dirs unit y

omit [DecidableEq J] in
include v hn o m pr lo hi hh loss hg hp motion su in
theorem signed_derivative {l : ℕ} (hl : l < N) (dirs : Fin (l+1) → E)
    (unit : ∀ i, ‖dirs i‖ ≤ 1) (p : picks g) (y : Out) :
    HasDerivAt (fun t : ℝ => ∫ z, reading (A₀ u)⁻¹ β (branch coord blocked g ext (generated G1 V s A₀ β ext.argument j g₀ dim) d₁ p y)
        (u + t • dirs 0) (Fin.tail dirs) z)
      (∫ z, reading (A₀ u)⁻¹ β (branch coord blocked g ext (generated G1 V s A₀ β ext.argument j g₀ dim) d₁ p y) u dirs z) 0 :=
  under coord blocked g pr lo hi motion.hl hh loss hg hp ext
      (generated_price G1 V v hn s o m motion dim) old (assemble motion s coord old su)
      m.domain (ownerProduct_nn G1) (fun _ => le_rfl) p y hl dirs unit

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.central
#print axioms XuGap.KernelJets.signed_return
#print axioms XuGap.KernelJets.signed_derivative
