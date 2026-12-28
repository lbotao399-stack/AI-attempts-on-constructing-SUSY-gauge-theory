import XuGap.LowComponentsPair

/-!
# The two endpoint weights before differentiating in logarithmic radius

The four in the radial integral comes from five powers here minus
one power for the differentiation. At the far endpoint the odd
field has weight nine halves.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {s a d b : V} {u : WeylPair} {χ : CompactTransfer} {v : Momentum} {R S : ℝ}
  (hx : x ≠ 0) (hs : LowComponent C false s 2) (ha : LowComponent C true a (5/2))
  (hd : LowComponent C true d (5/2)) (hb : LowComponent C false b 3)

include hx hs ha in
theorem MultipletChart.uniformW :
    UniformSlice Z (1+‖x‖) true
      (fun e => magnify (9/2) (C.lineW x s a (e:ℝ)⁻¹) e) := by
  have hp := ha.opposite hs hx
  have hq := hs.opposite ha hx
  norm_num at hp hq
  apply (hp.add hq).congr
  intro e c _
  simp only [Pi.add_apply,magnify,MultipletChart.lineW,smul_add]

include hx hs ha hd hb in
theorem MultipletChart.uniformM :
    UniformSlice Z (1+‖x‖) false
      (fun e => magnify 5 (C.lineM x s a d b (e:ℝ)⁻¹) e) := by
  have h₁ := hb.opposite hs hx
  have h₂ := hs.opposite hb hx
  have h₃ := hd.opposite ha hx
  have h₄ := ha.opposite hd hx
  norm_num at h₁ h₂ h₃ h₄
  apply ((h₁.sub h₂).add (h₃.add h₄)).congr
  intro e c _
  simp only [Pi.add_apply,Pi.sub_apply,magnify,MultipletChart.lineM,smul_add,smul_sub]

#print axioms XuGap.MultipletChart.uniformW
#print axioms XuGap.MultipletChart.uniformM

end XuGap
