import ChargeLimit.SectorPhase

/-! Exact support in the complex trace of the chiral generator. The
identity is tested before normalization by the partition function. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {A : Grassmann N} {q : ℤ}

def Homogeneous (q : ℤ) (A : Grassmann N) :=
  ∀ t : ℝ, Paper.subst (siteRotation t) A = phase t q • A

lemma Homogeneous.one (N : ℕ+) : Homogeneous 0 (1 : Grassmann N) := by
  intro t
  rw [map_one,Int.cast_zero,phase_zero,one_smul]

lemma Homogeneous.mul {B : Grassmann N} {s : ℤ}
    (ha : Homogeneous q A) (hb : Homogeneous s B) : Homogeneous (q+s) (A*B) := by
  intro t
  rw [map_mul,ha t,hb t,smul_mul_smul_comm,Int.cast_add,phase_add]

theorem rotate (cut : Lattice N) (V : GaugeField N) (hr : Paper.Regular V) (t : ℝ)
    (X : Grassmann N) :
    reading cut V (average N (Paper.subst (siteRotation t) X)) =
      phase t (latticeIndex cut V) * reading cut V (average N X) := by
  have h := fiber_rotation cut V hr t X
  rw [average_fiber,average_fiber,mul_left_comm (Complex.exp _)] at h
  exact mul_left_cancel₀ (partition_ne N) h

theorem Homogeneous.support (ha : Homogeneous q A) (cut : Lattice N) (V : GaugeField N)
    (hr : Paper.Regular V) (h : reading cut V (average N A) ≠ 0) :
    latticeIndex cut V = q := by
  apply phase_ext
  intro t
  have he := rotate cut V hr t A
  rw [ha t,map_smul,reading,mul_smul_comm,map_smul,smul_eq_mul] at he
  exact mul_right_cancel₀ h he.symm

theorem vacuum (cut : Lattice N) (V : GaugeField N) (hr : Paper.Regular V)
    (h : reading cut V 1 ≠ 0) : latticeIndex cut V = 0 := by
  have ha : average N 1 = 1 := (average_rule N).unit
  simpa only [Int.cast_zero] using (Homogeneous.one N).support cut V hr (by rwa [ha])

end ChargeLimit.Sector
