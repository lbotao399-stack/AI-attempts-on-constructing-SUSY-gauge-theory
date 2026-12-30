import Recovered.Motion
import Recovered.Conclusion

/-! One gauge-dependent table controls each true reading, with no hypothesis on the transported norm or pairing. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}
variable {x₀ : Sight p} {ε : ℝ} {f₁ f₂ : C(UnitBox,ℝ)}
theorem moving_columns (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    (Z : Motion d S.n a) (k : ℕ) :
    (∀ U ∈ region p S, identifies p (historyPrice p.s d) x₀.left x₀.right f₁ f₂ ε U k
      (Z.value U) ∧ stable Z.scalar U (d.scalar*markPrice p.s^2)) ∧
    (∀ V ∈ ball S, estimated (Z.graphs V) Z.scalar V (exponent a) (4*(S.n:ℝ)⁻¹^2) ∧
      stable Z.scalar V (d.scalar*4^2)) := by
  constructor
  · intro U q
    obtain ⟨f,g⟩ := s.magnetic (Z.table U) U q k
    exact ⟨f.2.2.2.2.2,g.2.1⟩
  · exact fun V v => s.vacuum (Z.table V) V v

theorem moving_formula (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    (Z : Motion d S.n a) (k : ℕ) (q : U ∈ region p S)
    {M : Type} {E : Chart S.n M} (F : Data E U) (h : agrees (Z.graphs U) F) :
    Z.value U = F.formula ∧
    (pairBand s.scale (Z.table U) q k).F = physicalGraph k U F.formula :=
  let z := output_on_patch s (Z.table U) k q F h
  ⟨z.1,z.2.1⟩

#print axioms XuGap.MagneticGrid.Recovered.moving_columns
#print axioms XuGap.MagneticGrid.Recovered.moving_formula

end XuGap.MagneticGrid.Recovered
end
