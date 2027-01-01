import ActualMinPhysicalComparisonColumns432

/-! Exact local orientation average in original Fields/Columns.
Every signed lift in the full finite orbit occurs once, including
stabilizer multiplicity. The actual input/output matrices are the
coordinate actions on physical signed coefficient columns.
Source only; literal local signed record covariance still needed
when substituting the physical T and P_w. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
open Matrix
variable {G F E:Type*}[Group G][Fintype G][Fintype F][Fintype E][DecidableEq F][DecidableEq E]
variable (DI:G→Matrix F F ℂ)(DO:G→Matrix E E ℂ)

/-- Left-equivariant finite orbit average; no arbitrary normalized
measure or choice of distinct orbit representatives. -/
def actualPhysicalOrientationAverage (T:Matrix E F ℂ):Matrix E F ℂ:=
  ((Fintype.card G:ℂ)⁻¹) • ∑g:G,DO g*T*DI g⁻¹

theorem actualPhysicalOrientationAverage_intertwines
    (hI:∀g h,DI (g*h)=DI g*DI h)
    (hO:∀g h,DO (g*h)=DO g*DO h)
    (T:Matrix E F ℂ)(h:G):
    actualPhysicalOrientationAverage DI DO T*DI h=
      DO h*actualPhysicalOrientationAverage DI DO T:=by
  classical
  unfold actualPhysicalOrientationAverage
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  congr 1
  calc
    (∑g:G,DO g*T*DI g⁻¹*DI h)=∑g:G,DO g*T*DI (g⁻¹*h):=by
      apply Finset.sum_congr rfl
      intro g _
      rw [hI,Matrix.mul_assoc]
    _=∑g:G,DO (h*g)*T*DI ((h*g)⁻¹*h):=by
      exact (Equiv.sum_comp (Equiv.mulLeft h)
        (fun g:G=>DO g*T*DI (g⁻¹*h))).symm
    _=∑g:G,DO h*(DO g*T*DI g⁻¹):=by
      apply Finset.sum_congr rfl
      intro g _
      rw [hO,mul_inv_rev]
      simp [Matrix.mul_assoc]

/-- Invert actual finite normalized reading matrix after signed
placement. Uniqueness of the normalized column follows by its
actual top reading inverse. -/
theorem actualPhysicalNormalizedIntertwine
    (R:Matrix E F ℂ)(M:Matrix F F ℂ)(Din:Matrix F F ℂ)(Dout:Matrix E E ℂ)
    (hM:IsUnit M)(hR:R*Din=Dout*R)(hTurn:M*Din=Din*M):
    (R*M⁻¹)*Din=Dout*(R*M⁻¹):=by
  rw [Matrix.mul_assoc,actualMinInverseCommutes Din M hM hTurn,
    ←Matrix.mul_assoc,hR,Matrix.mul_assoc]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalOrientationAverage_intertwines
#print axioms Step17Source.Occupied.Marked.actualPhysicalNormalizedIntertwine
