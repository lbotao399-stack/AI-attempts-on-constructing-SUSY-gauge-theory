import ActualWardIPauliInvariantTrace432
import ActualStationaryWardBasedFaceGauge432

noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix

/-- Traceless anti-Hermitian part, whose literal iPauli read
is the actual author physical curvature color. Applies even to
arbitrary complex matrix values, avoiding a new SU2 parameterization. -/
def actualWardSkew432 (H:Matrix (Fin 2) (Fin 2) ℂ):Matrix (Fin 2) (Fin 2) ℂ:=
  (1/2:ℂ) • (H-star H)

def actualWardSkewTracefree432 (H:Matrix (Fin 2) (Fin 2) ℂ):Matrix (Fin 2) (Fin 2) ℂ:=
  actualWardSkew432 H-(Matrix.trace (actualWardSkew432 H)/2) • 1

def actualWardPhysicalRead432 (H:Matrix (Fin 2) (Fin 2) ℂ)(a:Fin 3):ℝ:=
  -(1/2:ℝ)*(Matrix.trace (actualWardIPauli432 a*H)).re

/-- Exact three real coordinates of actual traceless skew
component. Color basis is literally Paper.pauli; no choice of
basis or independent fit. -/
theorem actualWardSkewTracefreeExpansion432 (H:Matrix (Fin 2) (Fin 2) ℂ):
    actualWardSkewTracefree432 H=
      ∑ a:Fin 3,(actualWardPhysicalRead432 H a:ℂ) • actualWardIPauli432 a:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [actualWardSkewTracefree432,actualWardSkew432,actualWardPhysicalRead432,
      actualWardIPauli432,Paper.pauli,Matrix.trace,Matrix.mul_apply,
      Matrix.smul_apply,Matrix.star_apply,Matrix.one_apply,
      Fin.sum_univ_two,Fin.sum_univ_three,smul_eq_mul,
      Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;>
    ring

theorem actualWardColorConjSub432 (g:Paper.SU2)
    (A B:Matrix (Fin 2) (Fin 2) ℂ):
    actualWardColorConj432 g (A-B)=
      actualWardColorConj432 g A-actualWardColorConj432 g B:=by
  simp [actualWardColorConj432,mul_sub,sub_mul]

theorem actualWardColorConjSmul432 (g:Paper.SU2)(s:ℂ)
    (A:Matrix (Fin 2) (Fin 2) ℂ):
    actualWardColorConj432 g (s • A)=s • actualWardColorConj432 g A:=by
  simp [actualWardColorConj432,Matrix.mul_smul,Matrix.smul_mul]

theorem actualWardColorConjStar432 (g:Paper.SU2)
    (A:Matrix (Fin 2) (Fin 2) ℂ):
    star (actualWardColorConj432 g A)=actualWardColorConj432 g (star A):=by
  simp [actualWardColorConj432,star_mul,mul_assoc]

theorem actualWardColorConjOne432 (g:Paper.SU2):
    actualWardColorConj432 g (1:Matrix (Fin 2) (Fin 2) ℂ)=1:=by
  have h:g.val*star g.val=1:=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  simp [actualWardColorConj432,h]

theorem actualWardSkewGauge432 (g:Paper.SU2)(H:Matrix (Fin 2) (Fin 2) ℂ):
    actualWardSkew432 (actualWardColorConj432 g H)=
      actualWardColorConj432 g (actualWardSkew432 H):=by
  unfold actualWardSkew432
  rw [actualWardColorConjStar432,←actualWardColorConjSub432,
    ←actualWardColorConjSmul432]

/-- True physical matrix representing curvature colors is common-root
conjugation covariant, exactly and at every group field. -/
theorem actualWardSkewTracefreeGauge432 (g:Paper.SU2)(H:Matrix (Fin 2) (Fin 2) ℂ):
    actualWardSkewTracefree432 (actualWardColorConj432 g H)=
      actualWardColorConj432 g (actualWardSkewTracefree432 H):=by
  unfold actualWardSkewTracefree432
  rw [actualWardSkewGauge432,actualWardColorConjTrace432,
    actualWardColorConjSub432,actualWardColorConjSmul432,actualWardColorConjOne432]

/-- Actual physical curvature read is exactly the original
based-value numerical color, no dictionary phase. -/
theorem actualWardPhysicalReadPaper432 (u:Paper.SU2)(a:Fin 3):
    actualWardPhysicalRead432 u.val a=actualStationaryPaperCurvature u a:=rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualWardSkewTracefreeExpansion432
#print axioms Step17Source.Occupied.Marked.actualWardSkewTracefreeGauge432
#print axioms Step17Source.Occupied.Marked.actualWardPhysicalReadPaper432
