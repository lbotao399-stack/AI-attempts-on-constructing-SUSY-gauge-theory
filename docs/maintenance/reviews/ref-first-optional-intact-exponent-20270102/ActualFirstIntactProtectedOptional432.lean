import Step05ActualFirstRegularEnergySelectedScalarReentry432
import Step05ActualPrimaryRemoteEAndShortTaylorOptionalVariants432

/-! Replace an original regular optional energy role by its
original protected analytic exponent BEFORE the intact default
product is expanded. No division by the intact factor. The
physical equality on nonzero intact product requires the actual
numeric nohole hull and original broad/default support proof.
Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked
open scoped BigOperators
variable {Z E:Type*}[Fintype E]
variable (eligible required:E→Bool)(raw good:E→Z→ℂ)
variable (hard outer:E→Z→ℝ)
def actualFirstRawOptionalExponent432(e:E)(z:Z):ℂ:=
  if eligible e && !required e then (hard e z:ℂ)*raw e z else 0
def actualFirstProtectedOptionalExponent432(e:E)(z:Z):ℂ:=
  if eligible e && !required e then
    if outer e z=0 then 0 else (outer e z:ℂ)*good e z
  else 0
def actualFirstProtectedOptionalMayer432(e:E)(z:Z):ℂ:=
  actualFirstOptionalExponentMayer432 (actualFirstProtectedOptionalExponent432 eligible required good outer e z)

theorem actualFirstIntactProtectedOptionalProduct432 (D:Z→ℂ)(z:Z)
    (hIntact:∀e:E,eligible e=true→required e=false→D z≠0→
      hard e z=1∧outer e z=1∧raw e z=good e z):
    D z*(∏e:E,Complex.exp (-actualFirstRawOptionalExponent432 eligible required raw hard e z))=
    D z*(∏e:E,Complex.exp (-actualFirstProtectedOptionalExponent432 eligible required good outer e z)):=by
  by_cases hD:D z=0
  · simp [hD]
  · congr 1
    apply Finset.prod_congr rfl
    intro e _
    unfold actualFirstRawOptionalExponent432 actualFirstProtectedOptionalExponent432
    by_cases he:eligible e=true
    · by_cases hr:required e=false
      · obtain ⟨hh,ho,hg⟩:=hIntact e he hr hD
        simp [he,hr,hh,ho,hg]
      · have hrt:required e=true:=by cases h:required e <;> simp_all
        simp [he,hrt]
    · have hef:eligible e=false:=by cases h:eligible e <;> simp_all
      simp [hef]

/-- Exact finite full product identity, then the original Mayer
expansion can proceed on the protected source. -/
theorem actualFirstIntactProtectedMayerProduct432 (D:Z→ℂ)(z:Z)
    (hIntact:∀e:E,eligible e=true→required e=false→D z≠0→
      hard e z=1∧outer e z=1∧raw e z=good e z):
    D z*(∏e:E,Complex.exp (-actualFirstRawOptionalExponent432 eligible required raw hard e z))=
    D z*(∏e:E,1+actualFirstProtectedOptionalMayer432 eligible required good outer e z):=by
  rw [actualFirstIntactProtectedOptionalProduct432 eligible required raw good hard outer D z hIntact]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  unfold actualFirstProtectedOptionalMayer432 actualFirstOptionalExponentMayer432
  ring

end Step17Source.Occupied.Marked.OlderReferenceFirst
