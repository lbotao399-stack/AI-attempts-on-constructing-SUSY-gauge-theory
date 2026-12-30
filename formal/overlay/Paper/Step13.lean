import Paper.Step10
import YM.CF.Buffered.Crowns

/-! # Step 13: all scales -/
noncomputable section
set_option maxRecDepth 3000
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.Tree Filter Finset
open YM.Push.SectorMeasure (Chi)
open YM.Pressure (temp)
open scoped Topology Matrix.Norms.L2Operator
lemma cap_bare (P : Setting) {n : ℕ+} (β : ℝ) (q : RG.BudgetPoint) (V : GaugeConfig (Scree.mid n P.block)) :
    capP (K:=P.K) P.U β q V = bareDensity P β q.threshold V := by
  unfold capP bareDensity
  classical
  by_cases hV : ∀ p, SU.group.chord (Lattice.faceValue V p) ≤ q.threshold
  · rw [if_pos hV,Set.indicator_of_mem (show V ∈ {U | RG.flags q.threshold U=∅} from (Buffered.Crust.flags_calm V _).mpr hV)]
  · rw [if_neg hV,Set.indicator_of_notMem (show V ∉ {U | RG.flags q.threshold U=∅} from fun a => hV ((Buffered.Crust.flags_calm V _).mp a))]

lemma whole {n : ℕ+} (X : GramM n) (h : X.slip = 0) : (⟨X.p,X.path,X.funds,X.beta,X.J,X.F,0,X.K,X.v⟩ : GramM n) = X := by
  cases X
  cases h
  rfl

namespace History
variable {P : Setting} {m : ℕ+} {k : ℕ} (H : History P m k)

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

/-- At the finest scale the density is that of the bare lattice theory. -/
lemma bare (V : GaugeConfig (H.side k)) (τ : Ids (H.side k)) :
    H.effective k (V,τ) = bareDensity P (4*H.inverseCoupling k) (H.radius k) V := by
  have e : H.steps.gram k = launch P.V.L (H.steps.gram k).beta (H.month.a k) (H.side k) :=
    H.steps.pull.boot.trans (by rw [hue_top]; rfl)
  have b : 4*H.inverseCoupling k=(H.steps.gram k).beta := by unfold inverseCoupling couplings; ring
  have h : H.effective k (V,τ) = capP (K:=P.K) P.U (H.steps.gram k).beta (H.month.a k) V := by
    unfold effective Ladder.density
    rw [H.slot le_rfl,e]
    exact core_b P.U P.V.L _ (H.month.a k) _ _ {(H.smooth k).paid with paid := fun i => ((H.smooth k).paid.paid i).shrink P.J.hr.le} (H.regular k).1 P.direct (H.room k) (V,τ)
  rw [h,b]
  exact cap_bare P _ _ V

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
end History

namespace Setting
variable (P : Setting)
lemma smallness_zero : Tendsto P.smallness atTop (𝓝 0) := by
  have h := (Fief.sizeK.main P.R.L).spine.mul (Fief.sizeK.tempo P.R.L).spine
  rw [mul_zero] at h
  exact h.comp P.expected_large
end Setting

/-- **Step 13.** The choices `P` exist, and the bounds `smallness j` tend to zero with increasing `j`. For given choices let `x` be a prescribed value of `4/g²` at the last scale, large enough and
outside a countable set. Then for every large enough period and every number `k` of block steps there is a bare coupling for which the `k` steps lead to `x`:
the density at the finest scale is that of the bare lattice theory, each step is exact for almost every gauge field, the partition function does not change, and at every scale the interaction is small and
`1/g²` is between 1/8 and 1/2 of the expected `4/g²`. The bounds do not depend on the period or on `k`. -/
theorem step13 : Nonempty Setting ∧ ∀ P : Setting, Tendsto P.smallness atTop (𝓝 0) ∧
    ∃ (x₀ : ℝ) (E : Set ℝ), E.Countable ∧ ∀ (x : ℝ) (h : P.genesis ≤ x), x₀ ≤ x → x ∉ E →
      ∃ m₀ : ℕ, ∀ M : ℕ+, m₀ ≤ M → ∀ k, ∃ H : History (P.withCoupling x h) (M*P.M) k,
        H.inverseCoupling 0 = x/4 ∧
        (∀ V τ, H.effective k (V,τ) = bareDensity P (4*H.inverseCoupling k) (H.radius k) V) ∧
        (∀ j<k, ∃ w : Haro.SpaceM, ‖w‖ ≤ P.R0 ((P.withCoupling x h).expected j) ∧ ∀ᵐ V ∂city (H.side j), H.effective j V = H.blockStep j (4*H.inverseCoupling (j+1)) w (H.effective (j+1)) V) ∧
        ∀ j ≤ k, H.partition j (H.couplings j) = H.partition k (H.couplings k) ∧ H.IsSmall j ((P.withCoupling x h).smallness j) (H.couplings j) ∧
          (P.withCoupling x h).expected j/8 ≤ H.inverseCoupling j ∧ H.inverseCoupling j ≤ (P.withCoupling x h).expected j/2 := by
  refine ⟨?_,fun P => ⟨P.smallness_zero,?_⟩⟩
  · obtain ⟨P,-,-⟩ := Preparation.heat_election 0
    exact ⟨P⟩
  obtain ⟨x₀,E,hE,-,h⟩ := history_exists P
  refine ⟨x₀,E,hE,fun x hx h₀ hn => ?_⟩
  obtain ⟨m₀,hm⟩ := h x hx h₀ hn
  refine ⟨m₀,fun M hM k => ?_⟩
  obtain ⟨H⟩ := hm M hM k
  exact ⟨H,H.prescribed,H.bare,H.step,fun j hj => ⟨H.total j hj,H.small j hj,H.near j hj⟩⟩
end Paper
