import SelectedSector.PhysicalFactors

/-! A lattice word at one site. Bosonic factors are scalars.
Gluino rows retain their original order and the parity is indexed
by their number. The factor of the cell volume occurs only once. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
open PositiveHistory
variable {r : FixedRegulator} {s : ActualU1ResidualStage}
open ActualMicroscopicRowsU01 ActualU1GaugeContinuityU01
variable {n : ℕ} [NeZero n]

structure Jet (p : Bool) where
  γ : List (Fin 4)
  bosons : List Curvature
  fermions : List Gluino
  degree : fermions.length % 2 = p.toNat

def latticePos (r : FixedRegulator) (x : ActualFiniteSU2OverlapU01.Site r.geometry.n) : Momentum :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    r.spacing * ((coord x (μ - 1)).val - (r.geometry.n:ℝ)/2)

def profile : List (Fin 4) → SpaceTest →L[ℂ] SpaceTest
  | [] => 1
  | μ :: ds => (SchwartzMap.pderivCLM ℂ (EuclideanSpace.single (μ+1) (1:ℝ))).comp (profile ds)

variable {p : Bool} (z : Jet p)
    (r : FixedRegulator) (x : ActualFiniteSU2OverlapU01.Site r.geometry.n)

def Jet.factor : C(r.gaugeConfig,ℂ) :=
  (z.bosons.map fun v => v.physical r x).prod

def Jet.site (c : ℂ) : Insertion r p where
  tests := z.fermions.map fun v => v.raw r x
  degree := by rw [List.length_map,z.degree]
  coefficient :=
    { toFun := fun f => ((r.spacing:ℂ)^4 * c * (profile z.γ f) (latticePos r x)) • z.factor r x
      map_add' := by
        intro f g
        rw [map_add,SchwartzMap.add_apply,mul_add,add_smul]
      map_smul' := by
        intro a f
        rw [map_smul,SchwartzMap.smul_apply,smul_eq_mul,mul_left_comm,← smul_smul]
        rfl }

theorem Jet.site_read (c : ℂ) (f : SpaceTest) (U : r.gaugeConfig) :
    ((z.site r x c).smear f).factor U =
      (r.spacing:ℂ)^4 * c * (profile z.γ f) (latticePos r x) *
        (z.bosons.map fun v => v.physical r x U).prod := by
  change (((r.spacing:ℂ)^4 * c * (profile z.γ f) (latticePos r x)) • z.factor r x) U = _
  rw [ContinuousMap.smul_apply,smul_eq_mul,factor]
  congr 1
  induction z.bosons with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.prod_cons,ContinuousMap.mul_apply,ih]

def Jet.block (c : ℂ) : List (Insertion r p) :=
  (Finset.univ : Finset (ActualFiniteSU2OverlapU01.Site r.geometry.n)).toList.map
    fun y => z.site r y c

#print axioms XuGap.SelectedSector.Jet
#print axioms XuGap.SelectedSector.latticePos
#print axioms XuGap.SelectedSector.profile
#print axioms XuGap.SelectedSector.Jet.factor
#print axioms XuGap.SelectedSector.Jet.site
#print axioms XuGap.SelectedSector.Jet.site_read
#print axioms XuGap.SelectedSector.Jet.block
end XuGap.SelectedSector
