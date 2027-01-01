import ActualPortTargetRawPastWord432
import ActualPortSU2HaarLight432
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
/-! Actual target matrix raw marked word scalar reads are continuous
and bounded on compact finite gauge field space, not requiring an
arbitrary abstract exterior topology. Same coefficients/ordered
product as true target. This pays finite raw tameness only. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube Matrix Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 900000
local instance : ContinuousInv TargetMatrixSU2 := ⟨by
  have h:Continuous fun g:TargetMatrixSU2=>star g.val:=continuous_subtype_val.star
  exact h.subtype_mk _⟩
local instance : IsTopologicalGroup TargetMatrixSU2 where
local instance : CompactSpace TargetMatrixSU2 := by
  refine isCompact_univ_iff.mp ?_
  have h:=isCompact_univ.image actualPortSU2MatrixContinuousLight432
  simpa [Set.image_univ,actualPortSU2MatrixEquiv432.surjective.range_eq] using h
local instance : SecondCountableTopology TargetMatrixSU2 :=
  inferInstanceAs (SecondCountableTopology {A : Fin 2 → Fin 2 → ℂ // A ∈ (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))})
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {N:Side}[LinearOrder (Tx N (Fin 3))]

theorem actualPortTargetRawStrengthCont432(x:Site N)(i j:Fin 4)(a:Fin 3):
    Continuous (fun U:TargetNativeGaugeField (N*2)=>actualPortTargetStrengthLight432 U x i j a):=by
  unfold actualPortTargetStrengthLight432
  have hP:Continuous (fun U:TargetNativeGaugeField (N*2)=>
      actualPortTargetPlaquette432 U (actualPortTargetNode432 x) i j):=by
    let y:=actualPortTargetNode432 x
    have h0:Continuous (fun U:TargetNativeGaugeField (N*2)=>U (y,i)):=continuous_apply _
    have h1:Continuous (fun U:TargetNativeGaugeField (N*2)=>U (y+actualPortTargetUnitStep432 i,j)):=continuous_apply _
    have h2:Continuous (fun U:TargetNativeGaugeField (N*2)=>U (y,j)):=continuous_apply _
    have h3:Continuous (fun U:TargetNativeGaugeField (N*2)=>U (y+actualPortTargetUnitStep432 j,i)):=continuous_apply _
    exact (h0.mul h1).mul ((h2.mul h3).inv)
  have hM:Continuous (fun U:TargetNativeGaugeField (N*2)=>(actualPortTargetPlaquette432 U (actualPortTargetNode432 x) i j).val):=
    continuous_subtype_val.comp hP
  have hE (b c:Fin 2):Continuous (fun U:TargetNativeGaugeField (N*2)=>
      (actualPortTargetPlaquette432 U (actualPortTargetNode432 x) i j).val b c):=
    (continuous_apply c).comp ((continuous_apply b).comp hM)
  have ht:Continuous (fun U:TargetNativeGaugeField (N*2)=>Matrix.trace
      (actualPortTargetPauli432 a*(actualPortTargetPlaquette432 U (actualPortTargetNode432 x) i j).val)):=by
    simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    exact ((continuous_const.mul (hE 0 0)).add (continuous_const.mul (hE 1 0))).add
      ((continuous_const.mul (hE 0 1)).add (continuous_const.mul (hE 1 1)))
  exact ht.div_const _

theorem actualPortTargetRawWordScalarCont432
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(w:List (Site N×ActualPortFieldLight432)):
    ∀r:actualPortGrass432 (Tx N (Fin 3))→ₗ[ℂ]ℂ,
      Continuous (fun U:TargetNativeGaugeField (N*2)=>r (actualPortTargetWord432 U Z w)):=by
  induction w with
  | nil=>
    intro r
    simpa [actualPortTargetWord432] using (continuous_const (y:=r 1):Continuous (fun _:TargetNativeGaugeField (N*2)=>r 1))
  | cons a w ih=>
    intro r
    have hL:∀ O:actualPortGrass432 (Tx N (Fin 3)),
        Continuous (fun U:TargetNativeGaugeField (N*2)=>r (O*actualPortTargetWord432 U Z w)):=fun O=>
      ih (r.comp (LinearMap.mulLeft ℂ O))
    simp only [actualPortTargetWord432,List.map_cons,List.prod_cons,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    apply continuous_finset_sum
    intro l hl
    apply continuous_const.mul
    change Continuous (fun U:TargetNativeGaugeField (N*2)=>r (actualPortLocalTargetField432 U a.1 l*actualPortTargetWord432 U Z w))
    cases l with
    | bilinear u=>exact hL (actualPortMarkedBilinearLight432 N a.1 (actualPortBilinearSpin432 u) 1)
    | strength rho sigma b=>
      simp only [actualPortLocalTargetField432,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
      apply continuous_finset_sum
      intro c hc
      exact (actualPortTargetRawStrengthCont432 a.1 rho sigma c).mul (hL (actualPortGrassGen432 (a.1,b,c)))

theorem actualPortTargetRawWordTame432
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(w:List (Site N×ActualPortFieldLight432))
    (r:actualPortGrass432 (Tx N (Fin 3))→ₗ[ℂ]ℂ):
    Measurable (fun U:TargetNativeGaugeField (N*2)=>r (actualPortTargetWord432 U Z w))∧
      ∃C:ℝ,∀U:TargetNativeGaugeField (N*2),‖r (actualPortTargetWord432 U Z w)‖≤C:=by
  have h:=actualPortTargetRawWordScalarCont432 Z w r
  refine ⟨h.measurable,?_⟩
  obtain ⟨C,hC⟩:BddAbove (Set.range fun U:TargetNativeGaugeField (N*2)=>‖r (actualPortTargetWord432 U Z w)‖):=
    (isCompact_range h.norm).bddAbove
  exact ⟨C,fun U=>hC (Set.mem_range_self U)⟩
end
end Paper
#print axioms Paper.actualPortTargetRawStrengthCont432
#print axioms Paper.actualPortTargetRawWordScalarCont432
#print axioms Paper.actualPortTargetRawWordTame432
