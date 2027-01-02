import SharpVariation.Refinement

/-! One increasing sequence of finite Borel partitions separates each finite spectrum after a field-dependent stage. Repeated eigenvalues remain in the same cell. -/
namespace XuGap.SharpVariation
noncomputable section
open scoped BigOperators

section
open MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n] (U : Config n)
local notation "d" => ModeProduct.spectrum (overlap U)

def list : ℕ → ℚ := (exists_surjective_nat ℚ).choose

def mesh (m : ℕ) (x : ℝ) (i : Fin m) := decide (x ≤ (list i : ℝ))

theorem measurable (m : ℕ) (c : Fin m → Bool) :
    MeasurableSet {x | mesh m x = c} := by
  have e : {x | mesh m x = c} = {x | ∀ i, mesh m x i = c i} := by
    ext x
    exact funext_iff
  rw [e,Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  have b : MeasurableSet {x : ℝ | x ≤ (list i : ℝ)} := measurableSet_Iic
  cases c i
  · simpa [mesh,Set.compl_setOf] using b.compl
  simpa [mesh] using b

theorem distinguish {x y : ℝ} (p : x < y) :
    ∀ᶠ m in atTop, mesh m x ≠ mesh m y := by
  obtain ⟨q,h,v⟩ := exists_rat_btwn p
  obtain ⟨i,hi⟩ := (exists_surjective_nat ℚ).choose_spec q
  have a : list i = q := hi
  filter_upwards [eventually_gt_atTop i] with m hm
  intro e
  have z := congrFun e ⟨i,hm⟩
  simp [mesh,a,h.le,not_le.mpr v] at z

theorem resolution : ∀ᶠ m in atTop, separates U (mesh m) := by
  unfold separates
  refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
  rcases lt_trichotomy (d i) (d j) with h|h|h
  · filter_upwards [distinguish h] with m a using fun b => (a b).elim
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [distinguish h] with m a using fun b => (a b.symm).elim

theorem refines (β : ℝ) {k : ℕ} (F : Config n → Fin k → Slot n → ℂ) :
    Monotone (fun m => CellMeasure.variation β U (mesh m) F) := by
  intro i j h
  dsimp only
  rw [CellMeasure.factor,CellMeasure.factor]
  exact mul_le_mul_of_nonneg_left
    (monotone U (mesh j) (mesh i) (fun f l => f (Fin.castLE h l)) (fun _ => rfl) _)
    (ActualU2GaugeMass.gauge_density_nonnegative β U)

end

/-! The greatest total variation over all finite spectral partitions is attained pointwise and is Borel. A countable family suffices regardless of the multiplicities. -/
section
open MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n] (U : Config n)
local notation "d" => ModeProduct.spectrum (overlap U)
variable (β : ℝ) {k : ℕ} (F : Config n → Fin k → Slot n → ℂ)
    (b : ∀ i j, Measurable (fun A => F A i j))
variable {ι : Type} [DecidableEq ι] [Fintype ι] (κ : ℝ → ι)
local notation "V" => fun (m : ℕ) (A : Config n) => CellMeasure.variation β A (mesh m) F
local notation "law" => linkMeasure n

def sharp := ⨆ m, V m U

theorem greatest (h : separates U κ) :
    sharp U β F = CellMeasure.variation β U κ F := by
  obtain ⟨m,hm⟩ := (resolution U).exists
  exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun l => gauge U κ (mesh l) h β F)
    (fun _ b => ⟨m,b.trans_le (gauge U (mesh m) κ hm β F)⟩)

theorem universal : CellMeasure.variation β U κ F ≤ sharp U β F := by
  obtain ⟨m,hm⟩ := (resolution U).exists
  rw [greatest U β F (mesh m) hm]
  exact gauge U (mesh m) κ hm β F

theorem nonnegative : 0 ≤ sharp U β F :=
  (CellMeasure.nonnegative β U (mesh 0) F).trans (universal U β F _)

theorem stabilize : ∀ᶠ m in atTop, V m U = sharp U β F := by
  filter_upwards [resolution U] with m hm using (greatest U β F _ hm).symm

theorem limit : Tendsto (fun m => V m U) atTop (𝓝 (sharp U β F)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [stabilize U β F] with m hm using hm.symm

include b in
theorem borel : Measurable (fun A => sharp A β F) :=
  Measurable.iSup (fun m => CellMeasure.measurable β _ (measurable m) F b)

end

end
end XuGap.SharpVariation
#print axioms XuGap.SharpVariation.list
#print axioms XuGap.SharpVariation.mesh
#print axioms XuGap.SharpVariation.measurable
#print axioms XuGap.SharpVariation.distinguish
#print axioms XuGap.SharpVariation.resolution
#print axioms XuGap.SharpVariation.refines
#print axioms XuGap.SharpVariation.sharp
#print axioms XuGap.SharpVariation.greatest
#print axioms XuGap.SharpVariation.universal
#print axioms XuGap.SharpVariation.nonnegative
#print axioms XuGap.SharpVariation.stabilize
#print axioms XuGap.SharpVariation.limit
#print axioms XuGap.SharpVariation.borel
