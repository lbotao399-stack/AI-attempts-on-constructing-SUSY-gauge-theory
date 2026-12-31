import ChargeLimit.SectorSupport
import ChargeLimit.ContactProduct

/-! The full one-parameter action on literal polynomials includes
all collision terms. It preserves the simultaneous product. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}

def action (N : ℕ+) (t : ℝ) : Contact.Map N :=
  (wick N 1).comp ((Paper.subst (siteRotation t)).toLinearMap.comp (wick N (-1)))

lemma act (t : ℝ) (A : Grassmann N) :
    action N t A = wick N 1 (Paper.subst (siteRotation t) (wick N (-1) A)) := rfl

lemma quarter_action (N : ℕ+) : action N (Real.pi/2) = rotateLiteral N := by
  rw [action,site_quarter]
  rfl

lemma site_add (s t : ℝ) : (siteRotation s : FieldOp N) * siteRotation t =
    siteRotation (t+s) := by
  rw [diagonal_spin,diagonal_spin,diagonal_spin,diagonal_mul_diagonal]
  congr 1
  funext p
  simp only [phase,Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem action_add (s t : ℝ) (A : Grassmann N) :
    action N t (action N s A) = action N (t+s) A := by
  rw [act,act,wick_left,Paper.subst_comp,site_add,act]

theorem action_zero (A : Grassmann N) : action N 0 A = A := by
  have he : (siteRotation 0 : FieldOp N) = 1 := by simp [siteRotation]
  rw [act,he,Paper.subst_one,wick_right]

theorem action_join (t : ℝ) (A B : Grassmann N) :
    action N t (Contact.join 1 A B) = Contact.join 1 (action N t A) (action N t B) := by
  rw [Contact.join,Contact.join,act,act,act,wick_left,wick_left,wick_left,map_mul]

theorem action_read (cut : Lattice N) (V : GaugeField N) (hr : Paper.Regular V)
    (t : ℝ) (A : Grassmann N) :
    reading cut V (action N t A) = phase t (latticeIndex cut V) * reading cut V A := by
  rw [act,wick_one,rotate cut V hr,← wick_one,wick_right]

end ChargeLimit.Sector
