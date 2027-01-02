import GoldMonth
import GoldJoint

/-! Actual Month meshes with the inverse-coupling shift applied to
the microscopic Wilson action only. The final block uses the unshifted
coupling on each path. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Paige
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section


/-- This support radius is chosen before the period, schedule, action
or either coupling path. It may be intersected with the Wilson collar
before constructing the smooth law. -/
def goldMeshRadius (L : Side) (hL : 1 < L.val) : ℝ := Classical.choose (mesh_entries L hL)

theorem goldMeshRadius_pos (L : Side) (hL : 1 < L.val) :
    0 < goldMeshRadius L hL := (Classical.choose_spec (mesh_entries L hL)).1

theorem matched_penalties {X A B : ℝ} (ha : matchedX X A)
    (hb : |A-B| ≤ 1) (p : ℝ) :
    |A*p| ≤ (2*X+1)*|p| ∧ |B*p| ≤ (2*X+1)*|p| := by
  obtain ⟨hl,hu⟩ := ha
  obtain ⟨hd,he⟩ := abs_le.mp hb
  rw [abs_mul,abs_mul]
  constructor <;> exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith))
    (abs_nonneg _)

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group}
    (V : Grace K R L) {δ : ℝ} {B : Side} {P : Grasp V.U B δ} (W : Grace.GivenX V P)
    {q : ℕ} {x : ℝ} (hx : 1 ≤ x) (T : Month x 1 6 2 q V W)
    (m : Side) (i : ℕ) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (β β' : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, matchedX (hat R.L x (i+1)) (β n (i+1)))
    (hp : Tendsto (fun n => ∑ j ∈ Finset.range (i+(d n+1)+1), |β n j - β' n j|)
      atTop (𝓝 0))
include hx hd hb hp

theorem month_mesh_entries :
    let k := fun n => i+(d n+1)
    let D := (2*hat R.L x (i+1)+1)*|K.bind.penalty|
    let ε := goldMeshRadius R.L (lt_of_lt_of_le (by decide : 1 < 4) V.tallX)
    ∀ᶠ n in atTop,
      (ChiralEntry (cell m B R.L (k n)) 0
        (actionCutoff (T.a (k n)).threshold (β n (k n)) (flowAction K.top.clip)) ∧
       |β n (i+1)*K.bind.penalty| ≤ D) ∧
      ∀ (w : SU2 → ℝ), IsCutoff w → (∀ g, w g ≠ 0 → size g ≤ ε) → ∀ c : ℝ,
        ChiralEntry (cell m B R.L (k n)) (β' n (k n)-c) w ∧
        |β' n (i+1)*K.bind.penalty| ≤ D := by
  intro k D ε
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop_mono (show d ≤ k from fun n => by dsimp [k]; omega) hd
  have hs := (Classical.choose_spec (mesh_entries R.L
    (lt_of_lt_of_le (by decide : 1 < 4) V.tallX))).2
  filter_upwards [hk.eventually (month_chiral_entry (n:=q) V W),hk.eventually hs,hb,
    hp.eventually (gt_mem_nhds zero_lt_one)] with n ha hw hβ hpath
  have hl : |β n (i+1) - β' n (i+1)| ≤ 1 :=
    (Finset.single_le_sum (f:=fun j => |β n j - β' n j|) (fun _ _ => abs_nonneg _)
      (show i+1 ∈ Finset.range (i+(d n+1)+1) from Finset.mem_range.mpr (by omega))).trans
      (le_of_lt hpath)
  obtain ⟨h₁,h₂⟩ := matched_penalties hβ hl K.bind.penalty
  exact ⟨⟨ha x hx T m _,h₁⟩,fun w hw' hw'' c => ⟨(hw m B).2 _ hw' hw'',h₂⟩⟩

end
end Paper.Occupied
