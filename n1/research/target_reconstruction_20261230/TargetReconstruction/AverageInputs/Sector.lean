import TargetReconstruction.AverageInputs.SectorLog
import TargetReconstruction.AverageInputs.SectorDefect

namespace TargetReconstruction.Average
open Complex Paper
noncomputable section
set_option maxHeartbeats 400000

namespace Sector
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {f : Fin 4 → Test} {s t : Fin 2 → Fin 4}

/-- No Euclidean time factor vanishes. -/
theorem factor_ne (l : Field) : timeFactor l ≠ 0 := by
  cases l with
  | bilinear => exact one_ne_zero
  | strength => simp only [timeFactor]; split_ifs <;> simp

/-- The Schwinger function at the selected positions. -/
def selected (U : QuantumTheory) (l : Fin 4 → Field) (f : Fin 4 → Test) {k : ℕ}
    (s : Fin k → Fin 4) : ℂ :=
  U.schwinger (l ∘ s) fun y => ∏ i, (f ∘ s) i (y i)

/-- Each pairing contains the same product of four time factors. -/
theorem selected_pair (T : Theory V) (j : (Field → ℂ) →ₗ[ℂ] V) (l : Fin 4 → Field)
    (f : Fin 4 → Test) (hst : Function.Bijective (Sum.elim s t)) :
    selected (T.seen j) l f s * selected (T.seen j) l f t =
      (∏ i, timeFactor (l i)) *
      (pair T f (fun i => j (unit (l i))) s * pair T f (fun i => j (unit (l i))) t) := by
  unfold selected
  rw [schwinger T j (l ∘ s) (f ∘ s), schwinger T j (l ∘ t) (f ∘ t),
    Wick.prod_split hst (fun i => timeFactor (l i))]
  exact mul_mul_mul_comm _ _ _ _

/-- The common nonzero time factor preserves failure of the pairing identity. -/
theorem wick_of_difference (T : Theory V) (j : (Field → ℂ) →ₗ[ℂ] V) (l : Fin 4 → Field)
    (hl : ∀ i, (l i).fermionic) (hf : ∀ i k, i < k → Separated (f i) (f k))
    (hne : difference T f (fun i => j (unit (l i))) ≠ 0) : WickDefect (T.seen j) := by
  refine ⟨l, f, hl, hf, ?_⟩
  let q := selected (T.seen j) l f (k := 2)
  change selected (T.seen j) l f ![0,1,2,3] ≠
    q ![0,1] * q ![2,3] - q ![0,2] * q ![1,3] + q ![0,3] * q ![1,2]
  have h4 : selected (T.seen j) l f ![0,1,2,3] =
      (∏ i, timeFactor (l i)) * smear T f (fun i => j (unit (l i))) := by
    rw [show (![0,1,2,3] : Fin 4 → Fin 4) = id by decide]
    exact schwinger T j l f
  have hp : ∏ i, timeFactor (l i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => factor_ne _
  unfold q
  rw [h4, selected_pair T j l f Wick.pairs_0123, selected_pair T j l f Wick.pairs_0213,
    selected_pair T j l f Wick.pairs_0312, ← mul_sub, ← mul_add]
  exact fun e => hne (sub_eq_zero.mpr (mul_left_cancel₀ hp e))

end Sector

/-- A failed pairing identity for the limits produces a fermionic Wick defect in the sector. -/
theorem defectNode : DefectNode := by
  intro V _ _ o T W _ j v f a b hv hf ha hb hne
  obtain ⟨n, hn⟩ := Sector.stage T (fun n i => j (v n i)) f a b ha hb hne
  obtain ⟨M, hM⟩ := Sector.difference_form W (hf n)
  have e : (M.compLinearMap (fun _ => j)) (v n) ≠ 0 := by
    rw [MultilinearMap.compLinearMap_apply, hM]
    exact hn
  obtain ⟨l, hl, h⟩ := Sector.component _ (v n) (hv n) e
  rw [MultilinearMap.compLinearMap_apply, hM] at h
  exact Sector.wick_of_difference T j l hl (hf n) h

end
end TargetReconstruction.Average
