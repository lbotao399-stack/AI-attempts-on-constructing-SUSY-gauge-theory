import Paper.PositiveCutoff

/-! # Support of the hard cutoff in the initial flow

In SU(2) the normalized Hilbert-Schmidt chord of the port equals the
operator norm distance used by the target. Each plaquette is counted
once, and both orientations obey the same bound. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open YM.CF.Cube

theorem chord_size (g : SU2) : SU.group.chord (toE g) = size g := by
  have h := SU.group.chord_price (toE g)
  change SU.group.chord (toE g) ^ 2 = 2 * (1 - (trace g.val).re / (↑(2 : ℕ) : ℝ)) at h
  push_cast at h
  have a : 2 - (trace g.val).re = SU.group.chord (toE g)^2 := by linarith
  apply (pow_left_inj₀ (SU.group.chord_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [size_trace,a,abs_of_nonneg (sq_nonneg _)]

theorem chord_face (U : GaugeField N) (p : YM.Lattice.Face (YM.Lattice.Per N)) :
    SU.group.chord (YM.Lattice.faceValue (fun e => toE (U e)) p) =
      size (plaquette U p.1 p.2.val.1 p.2.val.2) := by
  rw [YM.Lattice.faceValue,around_to,chord_size]

/-- The closed threshold set used by the gauge density of the flow. -/
def hardSet (N : ℕ+) (t : ℝ) : Set (GaugeField N) :=
  {U | ∀ p, SU.group.chord (YM.Lattice.faceValue (fun e => toE (U e)) p) ≤ t}

theorem hard_condition (U : GaugeField N) (t : ℝ) :
    U ∈ hardSet N t ↔ ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ t := by
  constructor
  · intro u x i j hij
    have v (i j) (h : i < j) : size (plaquette U x i j) ≤ t := by
      have a := u (x,⟨(i,j),h⟩)
      rw [chord_face] at a
      exact a
    rcases lt_or_gt_of_ne hij with h|h
    · exact v i j h
    change size (plaquette U x i j) ≤ t
    rw [plaquette_flip,size_inv]
    exact v j i h
  intro u p
  rw [chord_face]
  exact u _ _ _ (ne_of_lt p.2.property)

open YM.CF.Cube
open scoped Topology

theorem hard_closed (N : ℕ+) (t : ℝ) : IsClosed (hardSet N t) := by
  rw [show hardSet N t = {U | ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ t} from
    Set.ext fun U => hard_condition U t]
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => ?_
  apply isClosed_le _ continuous_const
  unfold plaquette
  fun_prop

theorem hard_neighborhood (N : ℕ+) {t : ℝ} (h : 0 < t) :
    hardSet N t ∈ 𝓝 (trivialField N) := by
  have e (x : Lattice N) (i j : Fin 4) :
      ∀ᶠ U in 𝓝 (trivialField N), ‖(plaquette U x i j).val - 1‖ < t := by
    have a : Continuous (fun U => ‖(plaquette U x i j).val - 1‖) := by
      unfold plaquette
      fun_prop
    exact a.continuousAt.eventually (gt_mem_nhds (by simp [plaquette_trivial,h]))
  have b := Filter.eventually_all.mpr (fun x => Filter.eventually_all.mpr
    (fun i => Filter.eventually_all.mpr (e x i)))
  exact b.mono fun U u => (hard_condition U t).mpr (fun x i j _ => (u x i j).le)

theorem hard_guard {e t : ℝ} (he : 0 < e) (a : t ≤ e/2)
    {U : GaugeField N} (h : U ∈ hardSet N t) :
    Guard (fun z => toE (U z)) e :=
  guard_of he U fun i j l d => ((hard_condition U t).mp h i j l d).trans a

end
end Paper.Occupied
