import WilsonRepresent

/-!
# Make one choice on both finite lists including duplicate spinors and directions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

theorem simultaneous_reading {I K Z W F : Type} [Nonempty F]
    (p : Finset I) (q : Finset K) (f : I → Z) (g : I → W) (u : K → Z) (v : K → W)
    (R : ℕ → Z → W → F → F → Prop)
    (hp : ∀ i ∈ p, ∀ᶠ b in atTop, ∃ x y, R b (f i) (g i) x y)
    (hq : ∀ j ∈ q, ∀ᶠ b in atTop, ∃ x y, R b (u j) (v j) x y) :
    ∀ᶠ b in atTop, ∃ X Y : Z → W → F,
      (∀ i ∈ p, R b (f i) (g i) (X (f i) (g i)) (Y (f i) (g i))) ∧
      (∀ j ∈ q, R b (u j) (v j) (X (u j) (v j)) (Y (u j) (v j))) := by
  filter_upwards [(eventually_all_finset p).mpr hp,(eventually_all_finset q).mpr hq]
    with b hb kb
  have h : ∀ z w, (∃ x y, R b z w x y) → ∃ x y, R b z w x y := fun _ _ a => a
  choose! X Y hxy using h
  exact ⟨X,Y,fun i hi => hxy _ _ (hb i hi),fun j hj => hxy _ _ (kb j hj)⟩

#print axioms XuGap.EnergyUnits.simultaneous_reading

end EnergyUnits
end XuGap
