import Paper.Step13
import ActualSmoothDeliveryJan02
import YM.CF.Buffered.Crowns

/-! # Step 13: all scales -/
noncomputable section
set_option maxRecDepth 3000
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.Tree Filter Finset
open YM.Push.SectorMeasure (Chi)
open YM.Pressure (temp)
open scoped Topology Matrix.Norms.L2Operator
structure PhysicalHistoryJan02 (P : Setting) (m : ℕ+) (k : ℕ) (kfun : ℝ → ℝ) (κ : ℝ) extends Ladder P m k where
  /-- Lower bounds of the constants that the steps divide out. -/
  weight : ℕ → ℝ
  /-- The effective actions at all scales, with the properties below. -/
  steps : PhysicalParcelJan02 P.J Chi.canonical P.h P.δ P.C P.R0 month fits.1 loom weight freq k kfun κ

namespace PhysicalHistoryJan02
variable {P : Setting} {m : ℕ+} {k : ℕ} {kfun : ℝ → ℝ} {κ : ℝ} (H : PhysicalHistoryJan02 P m k kfun κ)
/-- The parameters of the effective density at scale `j`. -/
def couplings (j : ℕ) : Couplings (H.side j) :=
  ⟨(H.steps.gram j).beta,(H.steps.gram j).F,(H.steps.gram j).K,(H.steps.gram j).v⟩
/-- The inverse coupling `1/g²` at scale `j`. -/
def inverseCoupling (j : ℕ) : ℝ := (H.couplings j).beta/4
/-- The effective density at scale `j`. -/
def effective (j : ℕ) : Orbit (H.side j) → Phys (H.side j) := H.density j (H.couplings j)
end PhysicalHistoryJan02

namespace PhysicalHistoryJan02
variable {P : Setting} {m : ℕ+} {k : ℕ} {kfun : ℝ → ℝ} {κ : ℝ} (H : PhysicalHistoryJan02 P m k kfun κ)

lemma room (j : ℕ) : P.U.roundZ ≤ (H.side j).val := P.J.gran.trans (H.smooth j).size

lemma slot {j : ℕ} (hj : j ≤ k) : H.action j (H.couplings j) = H.steps.gram j := by
  have o := H.steps.pull.owns j hj
  have s := (H.steps.pull.note j hj).tone
  have a : H.month.a j = (H.steps.gram j).p := o.width
  have b : P.V.L.path (k-j) = (H.steps.gram j).path := o.path
  have c : H.gluino.Q j = (H.steps.gram j).J := o.taste
  have d : P.K.top.clip = (H.steps.gram j).funds := o.fund
  unfold Ladder.action couplings
  rw [a,b,c,d]
  exact whole _ s

/-- Physical inverse bare coupling, distinguished from the compensated
native trial coordinate. The fixed trace collar shifts it by κ/2. -/
def physicalInverseBareCoupling : ℝ := H.inverseCoupling k - κ/2

/-- The actual fixed smooth top density on the original full Haar/tag
law, rather than pointwise on a threshold boundary. -/
lemma bare : H.effective k =ᵐ[city (H.side k)]
    actualSmoothBareRawJan02 (U:=P.U) kfun κ (4*H.inverseCoupling k) := by
  have b : 4*H.inverseCoupling k=(H.steps.gram k).beta := by unfold inverseCoupling couplings; ring
  rw [b]
  unfold effective Ladder.density
  rw [H.slot le_rfl]
  exact H.steps.pull.boot

lemma step (j : ℕ) (hj : j<k) : ∃ w : Haro.SpaceM, ‖w‖ ≤ P.R0 (P.expected j) ∧ ∀ᵐ V ∂city (H.side j),
    H.effective j V = H.blockStep j (4*H.inverseCoupling (j+1)) w (H.effective (j+1)) V := by
  have h := H.steps.pull.wear j hj
  have e : (H.steps.gram j).p = H.month.a j := (H.steps.pull.owns j hj.le).width.symm
  refine ⟨H.steps.wave j,H.steps.pull.tip j hj,(ae_fleet (H.regular j).2).mono fun V hV => ?_⟩
  have w := h V (by rw [e]; exact hV)
  have b : 4*H.inverseCoupling (j+1)=(H.couplings (j+1)).beta := by unfold inverseCoupling; ring
  rw [b]
  unfold effective
  rw [H.block,H.slot hj]
  unfold Ladder.density
  rw [H.slot hj.le]
  exact w.symm

lemma total (j : ℕ) (hj : j ≤ k) : H.partition j (H.couplings j) = H.partition k (H.couplings k) := by
  unfold Ladder.partition
  rw [H.slot hj,H.slot le_rfl]
  exact H.steps.balance j hj

lemma small (j : ℕ) (hj : j ≤ k) : H.IsSmall j (P.smallness j) (H.couplings j) := by
  have n := H.steps.pull.note j hj
  have o := H.steps.pull.owns j hj
  have a : H.month.a j = (H.steps.gram j).p := o.width
  have c : H.gluino.Q j = (H.steps.gram j).J := o.taste
  unfold Ladder.IsSmall
  rw [a,c]
  exact ⟨⟨n.buoy,n.nite⟩,n.dawn,n.warp⟩

lemma near (j : ℕ) (hj : j ≤ k) : P.expected j/8 ≤ H.inverseCoupling j ∧ H.inverseCoupling j ≤ P.expected j/2 := by
  obtain ⟨a,b⟩ := H.steps.pull.sift j hj
  unfold inverseCoupling couplings Setting.expected
  constructor <;> dsimp only <;> linarith

lemma prescribed : H.inverseCoupling 0 = P.x/4 := by
  unfold inverseCoupling couplings
  dsimp only
  rw [H.steps.pull.color,H.steps.due.unit]
end PhysicalHistoryJan02


end Paper
