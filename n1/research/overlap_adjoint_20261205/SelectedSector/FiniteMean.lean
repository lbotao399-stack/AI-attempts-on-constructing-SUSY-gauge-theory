import SelectedSector.OddRead

/-! Scalar subtraction is performed once for each individual
smearing, using its own finite normalized gauge integral. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
open PositiveHistory
variable {r : FixedRegulator} {s : ActualU1ResidualStage}

def Insertion.mean {p} (s : ActualU1ResidualStage) (a : Insertion s.reference p) :
    SpaceTest →ₗ[ℂ] ℂ where
  toFun f := Monomial.read s (a.smear f)
  map_add' f g := by
    have e : Monomial.integrand s (a.smear (f + g)) =
        Monomial.integrand s (a.smear f) + Monomial.integrand s (a.smear g) := by
      funext U
      simp only [Monomial.integrand,smear,map_add,Pi.add_apply,ContinuousMap.add_apply,add_mul]
      rfl
    rw [Monomial.read,e,integral_add' (Monomial.integrable (s:=s) (a.smear f))
      (Monomial.integrable (s:=s) (a.smear g)),add_div]
    rfl
  map_smul' c f := by
    have e : a.smear (c • f) = (a.smear f).scale c := by
      simp only [smear,map_smul,Monomial.scale]
    rw [e,Monomial.scale_read]
    rfl

def Insertion.scalar (r : FixedRegulator) (l : SpaceTest →ₗ[ℂ] ℂ) : Insertion r false :=
  ⟨(LinearMap.toSpanSingleton ℂ _ (1:C(r.gaugeConfig,ℂ))).comp l,[],rfl⟩

theorem Insertion.scalar_smear (l : SpaceTest →ₗ[ℂ] ℂ) (f : SpaceTest) :
    (scalar r l).smear f = (Monomial.unit r).scale (l f) := rfl

theorem Insertion.scalar_read (l : SpaceTest →ₗ[ℂ] ℂ) (f : SpaceTest) :
    Monomial.read s ((scalar s.reference l).smear f) = l f := by
  rw [scalar_smear,Monomial.scale_read,Monomial.empty,mul_one]

def meanList {p} (s : ActualU1ResidualStage) (a : List (Insertion s.reference p)) :=
  (a.map (Insertion.mean s)).sum

theorem meanList_apply {p} (a : List (Insertion s.reference p)) (f : SpaceTest) :
    meanList s a f = compoundRead s (a.map fun t => t.smear f) := by
  induction a with
  | nil => simp [meanList,compoundRead]
  | cons i a h =>
    change (Insertion.mean s i + meanList s a) f =
      Monomial.read s (i.smear f) + compoundRead s (a.map fun t => t.smear f)
    rw [LinearMap.add_apply,h]
    rfl

theorem meanList_odd (a : List (Insertion s.reference true)) : meanList s a = 0 := by
  ext f
  rw [meanList_apply]
  simp [compoundRead,Function.comp_def,Insertion.odd_read]

#print axioms XuGap.SelectedSector.Insertion.mean
#print axioms XuGap.SelectedSector.Insertion.scalar
#print axioms XuGap.SelectedSector.Insertion.scalar_smear
#print axioms XuGap.SelectedSector.Insertion.scalar_read
#print axioms XuGap.SelectedSector.meanList
#print axioms XuGap.SelectedSector.meanList_apply
#print axioms XuGap.SelectedSector.meanList_odd
end XuGap.SelectedSector
