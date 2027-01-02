import MeshPrice
import YM.CF.Vale.Sail
import YM.CF.Vale.Archer
import YM.SectorNext.LARGE_FIELD_REMAINDERS.Delay

/-! # From the three native budget projections to the compensated mesh price

Only the fields `buoy`, `tone`, `nite` of a level's Laurel are needed.
The four identities for the budget point, path, quadratic part and clip
are the corresponding projections of `pull.owns`. In particular the row
bounds of the quadratic part come from the same Last as the mesh step.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.CF.Vale YM.CF.Vale.Grace YM.Push.SectorMeasure
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder

section Budget
variable {s : Side} {X : GramM s} {Q : Sweep s → Prop} {h a b : ℝ}

private theorem frost_regular_nonneg (hh : 0 ≤ h) (hf : IncX Q X.F X.p h a) :
    0 ≤ a := by
  obtain ⟨v,hv,ha⟩ := hf.weight
  have hv' (i : Scree.Hub s) : 0 ≤ v i := by
    obtain ⟨w,hw,_,hcost⟩ := (hv i).worth
    refine le_trans ?_ hcost
    refine Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (by unfold Scree.tariff; positivity) (hw j)
  refine (Finset.sum_nonneg ?_).trans (ha 0)
  intro i _
  split
  · exact mul_nonneg (Real.exp_pos _).le (hv' i)
  · exact le_rfl

/-- The min and max below are definitionally the radius and cost of
`Py.levelQ` and `Py.cashU`. No new bound on the quadratic part is assumed. -/
theorem mesh_frost {D : YM.CF.Hom.Credit} (hh : 0 ≤ h)
    (hf : IncX Q X.F X.p h a) (hz : X.slip = 0) (hk : Dark Q X.K X.p h b)
    (hJ : YM.CF.Hom.InterestX D s X.J) :
    Graph.Ledger h a b (min (min D.f D.u) D.b) (max (max D.F D.U) D.B) X := by
  refine ⟨⟨hf.weight,fun _ p => False.elim p⟩,?_,
    ⟨hk.weight,fun _ p => False.elim p⟩,?_⟩
  · have ha := frost_regular_nonneg (X:=X) hh hf
    rw [hz]
    refine ⟨⟨0,fun i => Vale.rinse i X.p h,fun i => ?_⟩,fun _ p => False.elim p⟩
    simpa [RG.BudgetPoint.mass] using ha
  · obtain ⟨⟨u,v⟩,w⟩ := hJ.leanJ
    exact ⟨⟨Laic.qmon u ((le_max_left ..).trans (le_max_left ..))
        ((min_le_left ..).trans (min_le_left ..)),
      Laic.qmon v ((le_max_right ..).trans (le_max_left ..))
        ((min_le_left ..).trans (min_le_right ..))⟩,
      {w with pay := fun i =>
        (Pec.monk _ _ (min_le_right ..)).trans ((w.pay i).trans (le_max_right ..))}⟩
end Budget

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {m N B : Side} {U : Grasp V.U B δ} {W : GivenX V U}
    {J : Robes N V W} {q : Chi} {k i : ℕ}
local notation "Ω" => cell m B R.L

/-- The expression defining `Py.dleaf` at level `i`. -/
abbrev meshSmallness (L : Side) (x : ℝ) (i : ℕ) : ℝ :=
  SectorNext.Remainder.Scales.g SU.group L (hat L x i) * Pressure.temp (hat L x i)

theorem mesh_frost_ledger (H : MeshPath J q m k) (G : ∀ j, GramM (Ω j))
    {x h : ℝ} {Q : Sweep (Ω i) → Prop} (hh : 1 ≤ h)
    (hf : IncX Q (G i).F (G i).p h (meshSmallness R.L x i))
    (hz : (G i).slip = 0)
    (hk : Dark Q (G i).K (G i).p h (meshSmallness R.L x i))
    (htaste : H.X.Q i = (G i).J) :
    Graph.Ledger h (meshSmallness R.L x i) (meshSmallness R.L x i)
      (min (min W.C.f W.C.u) W.C.b) (max (max W.C.F W.C.U) W.C.B) (G i) := by
  apply mesh_frost (D:=W.C) (X:=G i) (zero_le_one.trans hh) hf hz hk
  rw [← htaste]
  exact H.X.sound i

/-- At fixed period and retained level the right side contains no cutoff
depth. The scalar increment estimate is used only for the preceding steps. -/
theorem mesh_frost_bound (H : MeshPath J q m k) (G : ∀ j, GramM (Ω j))
    (he : H.v i = denZ (G i) U (H.S i)) (c : ℕ → ℝ)
    (hc : ∀ j < i, |(G j).v.re - (G (j+1)).v.re| ≤ c j)
    {x h : ℝ} {N₀ : ℕ} (T : Month x 1 6 2 N₀ V W) (hh : 1 ≤ h)
    {Q : Sweep (Ω i) → Prop}
    (hf : IncX Q (G i).F (G i).p h (meshSmallness R.L x i))
    (hz : (G i).slip = 0)
    (hk : Dark Q (G i).K (G i).p h (meshSmallness R.L x i))
    (hwidth : T.a i = (G i).p) (hpath : V.L.path (k-i) = (G i).path)
    (htaste : H.X.Q i = (G i).J) (hfund : K.top.clip = (G i).funds)
    (hsift : matchedX (hat R.L x i) (G i).beta) (y : Orbit (Ω i)) :
    ‖Complex.exp (-(G 0).v) • H.v i y‖ ≤
      Real.exp ((∑ j ∈ Finset.range i, c j) +
        Graph.taxY (More (Ω i)) (2 * hat R.L x i) (Pressure.temp (hat R.L x i))
          |K.top.paths| V.W.bar +
        Window.flagBill (Ω i) (meshSmallness R.L x i) (meshSmallness R.L x i)
          (max (max W.C.F W.C.U) W.C.B)) := by
  have hl := mesh_frost_ledger (i:=i) (x:=x) H G hh hf hz hk htaste
  have hp : (G i).path.Bounds (G i).funds K.top.width K.top.paths V.W.bar := by
    rw [← hpath,← hfund]
    exact V.L.mood (k-i)
  have hr : 0 ≤ min (min W.C.f W.C.u) W.C.b :=
    (lt_min (lt_min W.C.posf W.C.posu) W.C.posb).le
  have hC : 0 ≤ max (max W.C.F W.C.U) W.C.B := W.C.posB.le.trans (le_max_right ..)
  have hβ : 0 ≤ (G i).beta := by linarith only [hsift.1,hsift.2]
  have ht : (G i).p.threshold = Pressure.temp (hat R.L x i) := by
    rw [← hwidth]
    exact (T.boot i).1
  exact mesh_compensated_bound H G he c hc hl hp hr hh hC hβ hsift.2 ht y

end
end Paper.Occupied
