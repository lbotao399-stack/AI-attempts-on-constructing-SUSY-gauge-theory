import ActualEvenContourBook
import YM.CF.Vp929.Contour.Hues
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator ComplexConjugate
open Forge Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
open Rush Scroll Paige Vault Phase Acorn Spire
attribute [local instance] opCStarAlgebra
open Vow Salt
open Ione Beau Haro Cascade
open scoped Mew
open Mew
variable {X Y:Type*}{n:Side}{P:BudgetPoint}{h v w:ℝ}{F:RegBudget n}{K:ForceBudget n}{t:Cusp n}
open YM.CF.Scree.EvenSource YM.CF.Vow.EvenSource
open Pressure
open Larch Push.AbsoluteSums Trees Wray Nor
variable {a b h₀:ℝ}{A A':Pax n}{B B':Cusp n}
lemma nextHueEven {X Y:Support (More n)}{F:Copy n}(q:EvenMedal P X Y F h a)(z:ℂ): EvenMedal P X Y (z • F) h (‖z‖*a):=by
 obtain ⟨Z,b,u,w,v'⟩:=q; refine ⟨⟨fun i j f g=> congrArg (z • ·) (Z.same i j f g),fun i=>(Z.lit i).smul z,Z.keeps.const_smul z,fun i j=>?_⟩,‖z‖ • b,fun i=>mul_nonneg (norm_nonneg _) (u i),fun i s _ t=>?_ ,?_ ⟩
 · let X:= hueV (tradew _ j); change z • _= X (z • _); rw [Z.gaugeX,map_smul]; rfl
 · let p:=w i s t; refine ⟨Eventually.of_forall (fun y=> (fineShape _).allP),fun j=>?_⟩; exact (p.haveP j).σ z
 unfold joinV; simp_rw [Pi.smul_apply,smul_eq_mul,mul_left_comm _ ‖z‖,← mul_sum]; exact mul_le_mul_of_nonneg_left v' (norm_nonneg _)
private lemma shadeEven (A:Aura n→ℝ)(z:ℝ)(o:Seat n): tallB (z • A) P.B h₀ o=z*tallB A P.B h₀ o:=by unfold tallB; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
namespace MonoEvenQ
protected lemma add (p:MonoEvenQ P h h₀ A a)(q:MonoEvenQ P h h₀ A' b): MonoEvenQ P h h₀ (A+A') (a+b):=by obtain ⟨r,P₀,f⟩:=p; obtain ⟨s,Q₁,g⟩:=q; refine ⟨r+s,fun i=>(P₀ i).plus (Q₁ i),fun i=>?_⟩; rw [tall_add]; exact add_le_add (f i) (g i)
protected lemma scale (p:MonoEvenQ P h h₀ A a)(z:ℂ): MonoEvenQ P h h₀ (z • A) (‖z‖*a):=by obtain ⟨r,Q₁,f⟩:=p; refine ⟨‖z‖ • r,fun i=>nextHueEven (Q₁ i) z,fun i=>?_⟩; rw [shadeEven (P:=P)]; exact mul_le_mul_of_nonneg_left (f i) (norm_nonneg _)
protected lemma sub (p:MonoEvenQ P h h₀ A a)(q:MonoEvenQ P h h₀ A' b): MonoEvenQ P h h₀ (A-A') (a+b) := by simpa [sub_eq_add_neg] using p.add (q.scale (-1))
protected lemma purse (p:MonoEvenQ P h h₀ A a)(q:a ≤ b):MonoEvenQ P h h₀ A b:= by obtain ⟨r,g,u⟩:= p; exact ⟨r,g,fun i=> (u i).trans q⟩
protected lemma fade (p:MonoEvenQ P h h₀ A a)(q:b ≤ h₀)(v:0≤h) : MonoEvenQ P h b A a:= by obtain ⟨r,g,u⟩:=p; exact ⟨r,g,fun z=>(tall_m _ (fun i=> (g i).wage v) q z).trans (u z)⟩
protected lemma zero : MonoEvenQ (n:=n) P h h₀ 0 0:= ⟨0,fun i=> EvenMedal.zeroT, fun i=> by simp [tallB]⟩
end MonoEvenQ
end YM.CF.Py.Rate
