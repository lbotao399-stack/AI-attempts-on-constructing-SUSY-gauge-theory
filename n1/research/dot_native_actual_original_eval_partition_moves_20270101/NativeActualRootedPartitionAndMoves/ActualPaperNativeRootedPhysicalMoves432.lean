import ActualPaperNativeRootedPhysicalPressForce432
import ActualPaperNativeRootedLocusIndependent432
import ActualPaperNativeRootedMove432
import ActualPaperPureChargeGauge432
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Spire YM.CF.Scroll YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 900000
variable {n:Side}
theorem actualPaperNativePhysicalMoveSupport432(s:Sweep n)(D:Support (More n)):
    D=(D.map (boxA s).symm.toEmbedding).image (affine s.s ((assembly n).embed s.b)):=by
  have h:(affine s.s ((assembly n).embed s.b))=boxA s:=funext fun x=>(sitA s x).symm
  rw [h]
  ext x
  constructor
  · intro hx
    refine Finset.mem_image.mpr ⟨(boxA s).symm x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    simp
  · intro hx
    obtain ⟨y,hy,hx⟩:=Finset.mem_image.mp hx
    obtain ⟨z,hz,hzy⟩:=Finset.mem_map.mp hy
    have he:z=x:=by
      calc z=(boxA s) ((boxA s).symm z):=by simp
           _=(boxA s) y:=congrArg (boxA s) hzy
           _=x:=hx
    simpa only [he] using hz
theorem actualPaperNativeFlashPureGauge432(s:Sweep n)(U:Pane n):
    ∃g:Seat n→SU.E,flashA s U=Lattice.gauge g (pull s.s ((assembly n).embed s.b) U):=by
  rw [revoke]
  cases h:s.charge
  · refine ⟨fun _=>1,?_⟩
    funext i; simp [h,Lattice.gauge]; rfl
  · refine ⟨fun _=>actualPaperSU2InnerJ432,?_⟩
    funext i
    rw [Function.comp_apply,actualPaperPolarTrueInner432]
    rfl
theorem actualPaperNativePhysicalScalarMove432(c:Clip)(β:ℝ)(b:BudgetPoint)(s:Sweep n)(X:Hub n)(U:Pane n):
    actualPaperNativeRootedScalar432 c β (moveHub s X) (flashA s U)=
      actualPaperNativeRootedScalar432 c β X U:=by
  obtain ⟨g,hg⟩:=actualPaperNativeFlashPureGauge432 s U
  rw [hg,(actualPaperNativeRootedRegular432 b c β (moveHub s X)).symmetry g]
  exact actualPaperNativeRootedScalarMove432 c β s.s ((assembly n).embed s.b) X (moveHub s X)
    (actualPaperNativePhysicalMoveSupport432 s X.val.2) U
theorem actualPaperNativePhysicalForceMove432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(s:Sweep n)(X:Force n)(U:Pane n):
    actualPaperNativeRootedForceComplex432 c b z r (moveForce s X) (flashA s U)=
      actualPaperNativeRootedForceComplex432 c b z r X U:=by
  obtain ⟨g,hg⟩:=actualPaperNativeFlashPureGauge432 s U
  rw [hg,actualPaperNativeRootedForceGauge432 c b z r (moveForce s X) g]
  exact actualPaperNativeRootedForceMove432 c b z r s.s ((assembly n).embed s.b) X (moveForce s X)
    (actualPaperNativePhysicalMoveSupport432 s X.val.2)
    (actualPaperNativePhysicalMoveSupport432 s X.val.1.val.2) U
/-- Actual complete regular IncX rooted budget and signed/gauge/frame face
law, all sweeps. True period is the doubled native physical fine lattice. -/
theorem actualPaperNativeRootedPhysicalInc432(k pwr:ℕ):
    ∃C δ:ℝ,0<C∧0<δ∧δ≤1∧∀b:BudgetPoint,b.order=k→b.power=pwr→b.threshold≤δ→2≤b.B→
      ∀(n:Side)(c:Clip),c.direct≤1→
      ∀(β h:ℝ),IncX (fun _=>True) (actualPaperNativeLocusRegArray432 (n:=n) c β) b h
        ((4*Fintype.card PlaqAxes:ℝ)*(Start.overhead b*(‖β‖*C*b.threshold^5))):=by
  obtain ⟨C,δ,hC,hδ,hδ1,hM⟩:=actualPaperNativeRootedPhysicalPress432 k pwr
  refine ⟨C,δ,hC,hδ,hδ1,fun b hb hp hd hB n c hc β h=>?_⟩
  constructor
  · refine ⟨actualPaperNativeRootedPrice432 b c β C,fun X=>hM b hb hp hd n c β h X,fun o=>?_⟩
    simpa only [eq_comm] using actualPaperNativeRootedBudget432 b hB c hc β C hC.le o
  · intro s _ U hU X V
    unfold actualPaperNativeLocusRegArray432
    rw [actualPaperNativePhysicalScalarMove432 c β b s X V]
    unfold actualPaperNativeLocusMold432 actualPaperNativeMold432
    change (actualPaperNativeRootedScalar432 c β X V) • (1:Cipher n)=
      paintR s.charge (detX s.s) (prepU (castX s) U (xtra s.charge) n)
        ((actualPaperNativeRootedScalar432 c β X V) • (1:Cipher n))
    rw [map_smul,map_one]
theorem actualPaperNativeRootedPhysicalDark432(b:BudgetPoint)(c:Clip)(z:ℂ)(r l σ κ γ h:ℝ)
    (hc:Decent c b)(hL:Start.Loan b l σ κ γ)(hz:l≤z.re)
    (hCost:Start.PacketCost b σ b.supportExponent γ)(part:Bool):
    let E:ForceBudget n:=fun X U=>actualPaperNativeMold432 n
      (if part then (actualPaperNativeRootedForceComplex432 c b z r X U.1).im
        else (actualPaperNativeRootedForceComplex432 c b z r X U.1).re)
    Dark (fun _=>True) E b h (Real.exp γ-1):=by
  intro E
  constructor
  · refine ⟨actualPaperNativeForcePay432 b σ,fun X=>actualPaperNativeRootedPhysicalForce432 b c z r l σ κ γ h hc hL hz X part,fun o=>?_⟩
    exact actualPaperNativeForceRootBudget432 b σ b.supportExponent γ hCost rfl o
  · intro s _ U hU X V τ hτ
    dsimp [E]
    rw [actualPaperNativePhysicalForceMove432 c b z r s X V]
    unfold actualPaperNativeMold432
    let v:ℝ:=if part then (actualPaperNativeRootedForceComplex432 c b z r X V).im
      else (actualPaperNativeRootedForceComplex432 c b z r X V).re
    change v • (1:Cipher n)=
      paintR s.charge (detX s.s) (prepU (castX s) U (xtra s.charge) n) (v • (1:Cipher n))
    rw [map_smul,map_one]
end
end Paper
#print axioms Paper.actualPaperNativePhysicalMoveSupport432
#print axioms Paper.actualPaperNativeFlashPureGauge432
#print axioms Paper.actualPaperNativePhysicalScalarMove432
#print axioms Paper.actualPaperNativePhysicalForceMove432
#print axioms Paper.actualPaperNativeRootedPhysicalInc432
#print axioms Paper.actualPaperNativeRootedPhysicalDark432
