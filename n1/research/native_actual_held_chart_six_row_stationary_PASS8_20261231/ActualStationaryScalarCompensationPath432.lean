import OriginalActualCompletePathMatrix948

/-! Actual positive log sign and stationary output scalar
Iout=R2(-ell)-u_f J_cl, followed by +u_f FULL clipped S_cl.
The retained nonlinear remainder is the original actual bank;
no extra beta. Finite path labels and exact signed read. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open scoped Matrix BigOperators
variable {G:Type}

def actualStationaryIoutPath432 (R Jcl:PathMatrix G G)(uf:ℂ):PathMatrix G G:=
  addPath R (scalePath (-uf) Jcl)

def actualStationaryPositiveScalarPath432 (R Jcl Log Scl:PathMatrix G G)
    (uf:ℂ):PathMatrix G G:=
  addPath (addPath (actualStationaryIoutPath432 R Jcl uf) Log) (scalePath uf Scl)

theorem actualStationaryPositiveScalarPath_signed432
    (R Jcl Log Scl:PathMatrix G G)(uf:ℂ):
    signed (actualStationaryPositiveScalarPath432 R Jcl Log Scl uf)=
      signed R+signed Log+uf • (signed Scl-signed Jcl):=by
  simp only [actualStationaryPositiveScalarPath432,actualStationaryIoutPath432,
    signed_addPath,signed_scalePath,neg_smul,smul_sub]
  abel

/-- Actual first stationary homogeneous degree-two cancellation.
The raw compression log is its own rooted quadratic coefficient,
and R is the literal curvature lift of its negative. Actual unit
action degree-two coefficient is Jcl (same metric). -/
theorem actualStationaryPositiveScalarDegree2_zero432
    (R Jcl Log Scl2:PathMatrix G G)(uf:ℂ)
    (hR:signed R= -signed Log)(hJ:signed Scl2=signed Jcl):
    signed (actualStationaryPositiveScalarPath432 R Jcl Log Scl2 uf)=0:=by
  rw [actualStationaryPositiveScalarPath_signed432,hR,hJ]
  simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStationaryPositiveScalarPath_signed432
#print axioms Step17Source.Occupied.Marked.actualStationaryPositiveScalarDegree2_zero432
