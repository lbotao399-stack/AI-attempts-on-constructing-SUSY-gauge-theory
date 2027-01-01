import Recon.Compose.Points
import Recon.Stmt.Fields

/-! # `RealTimeFields` from its nodes -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

theorem realTimeFields_of_nodes (hκ : ∃ κ, IsHeat κ) (hE : EnergyPositive Label) (hC : ConeOfHalf) (hF : FieldOfForm) (hL : FieldLinear)
    (hP : FormOfLabel Label) (hPL : FormLinear Label) (hPS : FormStar Label) (hPN : FormNull Label) (hW : WordSmooth Label) (hM : MatrixOfForm Label)
    (hS : StarOfForm) : RealTimeFields Label := by
  intro S G o ax K U a
  obtain ⟨κ, hκ⟩ := hκ
  have sp : U.SpectrumIn forwardCone := hC K.H U (hE S G o ax K U a)
  choose P pP rP using hP S G o ax K U a sp κ hκ
  choose f bf gf using fun V => hF K.H U sp κ hκ (P V) (pP V)
  have lin (c : ℂ) (V W : Label) (h : Test) : f (c • V + W) h = c • f V h + f W h :=
    hL K.H U sp κ hκ _ _ _ _ _ _ (pP V) (pP W) (bf V) (bf W) (bf _) (gf V) (gf W) (gf _) c
      (hPL S G o ax K U a sp κ hκ c V W _ _ _ (pP V) (pP W) (pP _) (rP V) (rP W) (rP _)) h
  have zero (V : Label) (z : ∀ ε > 0, P V ε = 0) : f V = 0 := by
    refine LinearMap.ext fun h => ?_
    have e := hL K.H U sp κ hκ _ _ _ _ _ _ (pP V) (pP V) (bf V) (bf V) (bf V) (gf V) (gf V) (gf V) 1
      (fun ε hε => by rw [z ε hε]; simp) h
    rw [one_smul] at e
    exact left_eq_add.mp e
  have f0 : f 0 = 0 := by
    refine LinearMap.ext fun h => ?_
    have e := lin 1 0 0 h
    rw [one_smul, one_smul, add_zero] at e
    exact left_eq_add.mp e
  let φ : Label →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ U.smooth :=
    { toFun := f
      map_add' := fun V W => LinearMap.ext fun h => by
        have e := lin 1 V W h
        rw [one_smul, one_smul] at e; exact e
      map_smul' := fun c V => LinearMap.ext fun h => by
        have e := lin c V 0 h
        rw [f0, add_zero, LinearMap.zero_apply, add_zero] at e; exact e }
  refine ⟨⟨K.cls [], hW S G o ax K U a sp [] positive_nil⟩, φ, ⟨rfl, hW S G o ax K U a sp, ?_⟩, ⟨fun V => (bf V).bound, ?_, fun V => (bf V).trans⟩,
    fun V hV => zero V (hPN S G o ax K U a sp κ hκ V hV _ (pP V) (rP V))⟩
  · exact fun F F' L V pF pL r => hM S G o ax K U a sp κ hκ V (P V) (f V) (pP V) (rP V) (bf V) (gf V) F F' L pF pL r
  · exact fun V h h' e v w => hS K.H U sp κ hκ _ _ _ _ (bf V) (bf (o.star V)) (gf V) (gf _)
      (hPS S G o ax K U a sp κ hκ V _ _ (pP V) (pP _) (rP V) (rP _)) h h' e v w

end Recon
