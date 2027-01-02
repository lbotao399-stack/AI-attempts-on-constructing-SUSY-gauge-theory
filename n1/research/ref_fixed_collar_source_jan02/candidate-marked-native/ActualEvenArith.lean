import ActualEvenRead
import ActualEvenSymCover
import YM.CF.Vp929.Budget.Arith
import YM.CF.Roots.Seat
import YM.CF.Fixed.Voltage.Replica

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Wisps Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator
open AnalyticBridge.Annulus1AD Ac Esti
open Atala Forge Cloak Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
attribute [local instance] opCStarAlgebra
open Rush Scroll Paige Vault Phase Acorn Spire
attribute [local instance] opCStarAlgebra
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew
open Ione Beau Haro Cascade Fixed.Voltage YM.CF.Scree.EvenSource YM.CF.Larch.EvenSource
open scoped Mew

variable {s : Side} {p : BudgetPoint} {j L : ℕ} {h a b : ℝ} {P Q : Corr s} {I : Interest s}
protected lemma _root_.YM.CF.Scree.EvenSource.EvenCost.mono (A : EvenCost p h a P) (q : a ≤ b) : EvenCost p h b P := by
  obtain ⟨⟨f,g,k⟩,t⟩:=A.inc
  obtain ⟨⟨ff,gg,kk⟩,tt⟩:=A.dark
  exact ⟨⟨⟨f,g,fun i=>(k i).trans q⟩,t⟩,⟨⟨ff,gg,fun i=>(kk i).trans q⟩,tt⟩⟩
protected lemma _root_.YM.CF.Scree.EvenSource.EvenCharged.mono (A : EvenCharged p I j L h a P) (q : a ≤ b) : EvenCharged p I j L h b P :=
  { A with toEvenCost := A.toEvenCost.mono q }
lemma darkEven_smul {Q : Sweep s → Prop} {F : ForceBudget s} (A : EvenDark Q F p h a) (b : ℝ) : EvenDark Q (b • F) p h (|b| *a) := by
  obtain ⟨f,t,z⟩:= A.weight
  refine ⟨⟨|b| • f, ?_, fun x=>?_⟩, fun s S V B X W T p=>?_⟩
  · intro X; change EvenForceB p X (b • F X) h (|b| *f X)
    simpa only [Complex.norm_real, Real.norm_eq_abs, Complex.coe_smul] using Roots.EvenSource.dúe X (F X) (t X) (b:ℂ)
  · refine (mul_le_mul_of_nonneg_left (z x) (abs_nonneg b)).trans' (le_of_eq ?_)
    rw [mul_sum]; apply sum_congr rfl; intro i _; split <;> simp only [mul_zero, BudgetPoint.mass, Pi.smul_apply, smul_eq_mul] <;> ring
  simp only [Pi.smul_apply,map_smul,A.face s S V B X W T p]
protected lemma _root_.YM.CF.Scree.EvenSource.EvenCost.add (A : EvenCost p h a P) (B : EvenCost p h b Q) : EvenCost p h (a+b) (P+Q) :=
  ⟨incEvenAdd A.inc B.inc, cloudyEven p Utrue A.dark B.dark⟩
lemma crestEven {Q:Sweep s→Prop}{F:RegBudget s}(A:EvenIncX Q F p h a)(c:ℝ):
    EvenIncX Q (c • F) p h (|c|*a) := by
  obtain ⟨f,t,z⟩:=A.weight
  refine ⟨⟨|c| • f,fun i=>?_,fun x=>?_⟩,fun s S V v i U=>?_⟩
  · simpa only [Complex.norm_real,Real.norm_eq_abs,Complex.coe_smul] using
      Roots.EvenSource.súe i (F i) (t i) (c:ℂ)
  · refine (mul_le_mul_of_nonneg_left (z x) (abs_nonneg c)).trans' (le_of_eq ?_)
    rw [mul_sum]; apply sum_congr rfl; intro i _; split <;>
      simp only [mul_zero,BudgetPoint.mass,Pi.smul_apply,smul_eq_mul] <;> ring
  simp only [Pi.smul_apply,map_smul,A.face s S V v i U]

lemma ionicEvenScale {F:RegBudget s}{Q:Sweep s→Prop}
    (T:Ionic p L F)(A:EvenIncX Q F p h a)(hh:0≤h)(c:ℝ):Ionic p L (c • F):=by
  intro X u g; obtain ⟨f,t,v⟩:=A.weight
  exact Beau.spark_g (X₀:=X) (T X u g) (((t X).scalarSigns hh 1 (ping_f p _)).paid.of_le
    (Nat.cast_le.mpr ((by norm_num:(2:ℕ)≤6).trans p.order_ge))) c
lemma ionicEvenAdd {F G:RegBudget s}{Q:Sweep s→Prop}
    (T:Ionic p L F)(U:Ionic p L G)(A:EvenIncX Q F p h a)(B:EvenIncX Q G p h b)(hh:0≤h):Ionic p L (F+G):=by
  intro X u g; obtain ⟨f,t,v⟩:=A.weight; obtain ⟨e,j,k⟩:=B.weight
  have h2: (2:ℕ)≤p.order:= (by norm_num:(2:ℕ)≤6).trans p.order_ge
  exact Beau.spark_c (X₀:=X) (T X u g) (U X u g)
    (((t X).scalarSigns hh 1 (ping_f p _)).paid.of_le (Nat.cast_le.mpr h2))
    (((j X).scalarSigns hh 1 (ping_f p _)).paid.of_le (Nat.cast_le.mpr h2))

protected lemma _root_.YM.CF.Scree.EvenSource.EvenCost.smul (A : EvenCost p h a P) (c : ℝ) : EvenCost p h (|c| *a) (c • P) :=
  ⟨crestEven A.inc c, darkEven_smul A.dark _⟩
protected lemma _root_.YM.CF.Scree.EvenSource.EvenCharged.add (A : EvenCharged p I j L h a P) (B : EvenCharged p I j L h b Q) (hh : 0 ≤ h) :
    EvenCharged p I j L h (a+b) (P+Q) := by
  refine ⟨A.toEvenCost.add B.toEvenCost, ionicEvenAdd A.dawn B.dawn A.inc B.inc hh, ?_⟩
  let Ψ:= potions (s:=s) (treeΘ p L) I.M j
  change Tap.NullW (Ψ (P.1+Q.1)); have hP : Tap.NullW (Ψ P.1) := A.warp; have hQ : Tap.NullW (Ψ Q.1) := B.warp
  rw [map_add]; refine ⟨by rw [Pi.add_apply,hP.still,hQ.still,add_zero], fun i=>?_⟩
  exact ((hP.free i).add (hQ.free i)).congr_deriv (add_zero _)
protected lemma _root_.YM.CF.Scree.EvenSource.EvenCharged.smul (A : EvenCharged p I j L h a P) (c : ℝ) (hh : 0 ≤ h) : EvenCharged p I j L h (|c| *a) (c • P) := by
  refine ⟨A.toEvenCost.smul c,ionicEvenScale A.dawn A.inc hh c,?_⟩
  let Ψ:= potions (s:=s) (treeΘ p L) I.M j
  change Tap.NullW (Ψ (c • P.1)); have hP : Tap.NullW (Ψ P.1) := A.warp
  rw [map_smul]; refine ⟨by rw [Pi.smul_apply,hP.still,smul_zero], fun i=>?_⟩
  exact ((hP.free i).const_smul c).congr_deriv (smul_zero _)
protected lemma _root_.YM.CF.Scree.EvenSource.EvenCost.sub (A : EvenCost p h a P) (B : EvenCost p h b Q) : EvenCost p h (a+b) (P-Q) := by
  simpa [sub_eq_add_neg] using A.add (B.smul (-1))
protected lemma _root_.YM.CF.Scree.EvenSource.EvenCharged.sub (A : EvenCharged p I j L h a P) (B : EvenCharged p I j L h b Q) (hh : 0 ≤ h) :
    EvenCharged p I j L h (a+b) (P-Q) := by simpa [sub_eq_add_neg] using A.add (B.smul (-1) hh) hh
protected lemma _root_.YM.CF.Scree.EvenSource.EvenCharged.zero : EvenCharged p I j L h 0 (0:Corr s) :=
  EvenCharged.ofNeutral Charged.zero

protected lemma _root_.YM.CF.Scree.EvenSource.EvenCost.nonneg (A:EvenCost p h a P)(hh:1≤h):0≤a:=by
  obtain ⟨v,w,q⟩:=A.inc.weight
  apply le_trans (b:=∑ i:Hub s, if (0:Seat s)=i.val.1 then p.mass i.val.2 (v i) else 0) _ (q 0)
  apply Finset.sum_nonneg
  intro i _
  split
  · have hv:= ((w i).scalarSigns (zero_le_one.trans hh) 1 (ping_f p _)).grade
    unfold BudgetPoint.mass
    positivity
  · exact le_rfl
end YM.CF.Py.Rate
