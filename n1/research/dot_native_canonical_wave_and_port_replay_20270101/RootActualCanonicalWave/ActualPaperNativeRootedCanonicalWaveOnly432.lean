import ActualPaperNativeRootedIonicMintPrefix432
import ActualPaperNativeRootedDenZIndependent432

/-! Literal Stage.API Canonical test source prefix on the actual native
launch. The SpaceM definition is the literal Song.Agape prefix using
the original Tap.Mind; spike is the literal VerifiedReset.Projection
definition. This is not a full original Stage.API coimport. -/
namespace Paper.NativeStagePrefix432
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.CF.Scroll YM.CF.Tap YM.CF.Rush YM.CF.SU YM.CF.Paige YM.CF.Spire YM.Lattice YM.RG YM.Wilson YM.WilsonStartup YM.Bloch YM.Laurent Matrix Finset Filter
open scoped Classical BigOperators ContDiff Topology InnerProductSpace Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 800000
variable {n:Side}

def spike (G : Gauge) : G.Color := if _h : Nontrivial G.Color then (exists_norm_eq G.Color zero_le_one).choose else 0
abbrev sites (s : Side) : ℝ := ((More s).val:ℝ)^4
abbrev SpaceM:Submodule ℝ (Op SU.Slot) where
  carrier:={z|Mind z}
  add_mem':=fun {x y} (p:Mind x)(g:Mind y)=>show Mind (x+y) from
    ⟨fun i=>by rw [mul_add,p.firm,g.firm,add_mul],by rw [star_add,p.adj,g.adj],by rw [cc_add,p.realV,g.realV]⟩
  zero_mem':=show Mind 0 from ⟨fun i=>by simp,star_zero _,cc_zero⟩
  smul_mem':=fun i v (h:Mind v)=>show Mind (i • v) from
    ⟨fun j=>by rw [Matrix.mul_smul,Matrix.smul_mul,h.firm],by simp [star_smul,h.adj],by rw [cc_rsmul,h.realV]⟩

def projectorMind : Op SU.Slot →ₗ[ℝ] SpaceM :=
  SpaceM.projectionOnto _ (exists_isCompl SpaceM).choose_spec

def transverse (q:ℝ):tangD n:=fun i=>if i.2=1 then
  (Real.sin (q*(lift i.1 0:ℝ)) / q) • spike SU.group else 0

def gaugeTest (q:ℝ) (F:RegBudget n) (p:BudgetPoint):ℝ:=
  (sites n)⁻¹ * iteratedDeriv 2 (fun x:ℝ=>(pane (exponentL p F (increment 1 (x • transverse q)))).re) 0

def signs (b:Bool):ℝ:=if b then 1 else -1

def waveTest (q:ℝ)(F:RegBudget n)(k:ℕ)(M:Male):SpaceM:=
  projectorMind (Tap.spaX ((16*q)⁻¹ • ∑η:Axis→Bool,signs (η 0) •
    Tap.potion k M (NativeHaroPrefix432.heroP (NativeHaroPrefix432.StackL F univ))
      (fun i=>q*signs (η i))) 0)

def Canonical(q:ℝ)(X:GramM n)(j:ℕ):Prop:=
  gaugeTest q X.F X.p=0∧waveTest q X.F j X.J.M=0

theorem actualNativeCanonicalWave432(c:Clip)(β:ℝ)(q:ℝ)(k:ℕ)(M:Male):
    waveTest q (actualPaperNativeLocusRegArray432 (n:=n) c β) k M=0:=by
  unfold waveTest
  change projectorMind (Tap.spaX ((16*q)⁻¹ • ∑η:Axis→Bool,signs (η 0) •
    Tap.potion k M (NativeHaroPrefix432.heroP
      (NativeHaroPrefix432.StackL (actualPaperNativeRootedRegArray432 c β) univ))
      (fun i=>q*signs (η i))) 0)=0
  rw [NativeHaroPrefix432.actualRootedStackZeroPrefix432,NativeHaroPrefix432.actualHeroZeroPrefix432]
  have hz:Tap.potion k M (0:Momentum→Pal)=0:=by funext p;simp [Tap.potion]
  rw [hz]
  have hz0:Tap.spaX (0:Op (SpinIdx×SU.Slot)) 0=0:=by
    ext i j
    simp [Tap.spaX,Tap.spot]
    change (0:ℂ)+0=0
    exact add_zero 0
  simp only [Pi.zero_apply,smul_zero,Finset.sum_const_zero,hz0,map_zero]


end
end Paper.NativeStagePrefix432
#print axioms Paper.NativeStagePrefix432.actualNativeCanonicalWave432
