import XuGap.BoostClock
import XuGap.EffectSeparation
import XuGap.SmallMeasurement

/-!
# The D.6 time slices at arbitrary positive physical energy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

def heatClock (T : ℝ) (j : ℕ) : SliceClock j where
  value p := min ((j:ℝ)+1) (max j (p.1 / T))
  measurable := measurable_const.min (measurable_const.max (measurable_fst.div_const _))
  bounds p := ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

def heatSlice (T : ℝ) (j : ℕ) (p : FourMomentum) : ℂ :=
  sliceSymbol j (p.1 / T, p.2)

theorem heatSlice_bdd (T : ℝ) (j : ℕ) : BoundedSymbol (heatSlice T j) :=
  ⟨(slice_bounded j).1.comp ((measurable_fst.div_const T).prodMk measurable_snd),
    1, fun _ => slice_unit j _⟩

theorem heatSlice_zero {T : ℝ} (ht : 0 < T) : heatSlice T 0 = energySymbol T := by
  funext p
  simp [heatSlice,slice_zero,energySymbol,div_le_iff₀ ht]

omit [CompleteSpace H] in
theorem heatSlice_orth (S : JointSpectrum H) {T : ℝ} (ht : 0 < T) (j : ℕ) (hj : j ≠ 0) :
    S.cut T * S.read (heatSlice T j) = 0 := by
  rw [JointSpectrum.cut, ← heatSlice_zero ht, ← S.mul (heatSlice_bdd _ _) (heatSlice_bdd _ _)]
  refine Eq.trans (congrArg S.read ?_) S.zero
  exact funext fun _ => slice_disjoint (Nat.pos_of_ne_zero hj) _

omit [CompleteSpace H] in
theorem heatClock_ground (hg : S.cut 0 Ω = Ω) {T : ℝ} (ht : 0 < T) (u : ℝ) :
    (heatClock T 0).group S u Ω = Ω := by
  have h : (heatClock T 0).group S u * S.cut 0 = S.cut 0 := by
    rw [SliceClock.group,JointSpectrum.cut,
      ← S.mul ((heatClock T 0).phase_bounded _) (energySymbol_bounded _)]
    apply congrArg S.read
    funext p
    by_cases h : p.1 ≤ 0
    · simp [timePhase,heatClock,energySymbol,h,max_eq_left (div_nonpos_of_nonpos_of_nonneg h ht.le)]
    simp [energySymbol,h]
  have a := congrArg (fun A : H →L[ℂ] H => A Ω) h
  simpa only [ContinuousLinearMap.mul_apply,hg] using a

theorem heat_hermitian (S : JointSpectrum H) (T : ℝ) : IsSelfAdjoint (S.cut T) := by
  change ContinuousLinearMap.adjoint (S.cut T) = S.cut T
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,(S.cut_band _).hermitian]

def heatCuts (hg : S.cut 0 Ω = Ω) {T : ℝ} (ht : 0 < T) : LiftCuts (S.cut T) Ω where
  piece j := S.read (heatSlice T j)
  initial := by rw [heatSlice_zero ht]; rfl
  norm j := S.cost (heatSlice_bdd _ _) _ (fun _ => slice_unit j _)
  idem := S.nested le_rfl
  hermitian := heat_hermitian S T
  orth := heatSlice_orth S ht
  vacuum := S.cut_ground hg ht.le
  generator j := (heatClock T j).generator S
  unit j := (heatClock T j).unit S
  U j := (heatClock T j).group S
  start j := (heatClock T j).origin S
  contract j := (heatClock T j).contract S
  reduce j t := S.borel_commute (energySymbol_bounded _) ((heatClock T j).phase_bounded _)
  positive j := (heatClock T j).positive S
  negative := (heatClock T 0).negative S
  commute t := S.borel_commute (heatClock T 0).cost ((heatClock T 0).phase_bounded _)
  fixed := heatClock_ground hg ht

#print axioms XuGap.EnergyUnits.heatSlice_bdd
#print axioms XuGap.EnergyUnits.heatSlice_zero
#print axioms XuGap.EnergyUnits.heatSlice_orth
#print axioms XuGap.EnergyUnits.heatClock_ground
#print axioms XuGap.EnergyUnits.heat_hermitian

end EnergyUnits
end XuGap
