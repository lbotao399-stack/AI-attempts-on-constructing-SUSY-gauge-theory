import PhysicalSector.SmearedMoment
import PhysicalSector.Probes
import PhysicalSector.Rank

/-! A second derivation of the rank bound. No pointwise short-distance
assumption, exchange of point limits, or rank hypothesis on the vacua. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag.FieldNodes Module
open scoped Topology ComplexConjugate
attribute [-instance] SchwartzKernel.instMeasurableSpacePts
namespace PhysicalSector

variable {M : Mixture} {o : Ops} {S : Schwinger} {P : Points}
    {D : Decomposition M.T}
    {G : D.Λ → ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ}

set_option maxHeartbeats 1000000 in
theorem smeared_rank_ae (b : Built S P o M) (hd : Decomposes D)
    (hc : ∀ᵐ a ∂D.μ, ∀ k (V : Fin k → Label), Continues (D.F a).theory (fun j => M.read (V j)) (G a k V))
    (avg : Averages S (before_rank M D G)) (test : SmearedRank S o) (n : ℕ) :
    ∀ᵐ a ∂D.μ, finrank ℂ ↥(stationary M (D.F a) ⊓ Label.dim n) ≤
      finrank ℂ ↥(freeNull ⊓ Label.dim n) := by
  obtain ⟨d, A, size, det, ex⟩ := test n
  choose V W x hx est using fun q : ℕ => ex (1 / ((q : ℝ) + 1)) (by positivity)
  let B (q : ℕ) (i j : Fin d) := ![W q i, o.der 0 (V q j)]
  let U (q : ℕ) (a : D.Λ) (i j : Fin d) := G a 2 (B q i j)
  let Y (q : ℕ) (a : D.Λ) := Matrix.of fun i j => (before_rank M D G).corr a (B q i j) (x q i)
  have bounds (q : ℕ) (i j : Fin d) :
      Integrable (fun a => ‖Y q a i j - A i j‖^2) D.μ ∧
        (∫ a, ‖Y q a i j - A i j‖^2 ∂D.μ) < 1 / ((q : ℝ) + 1) := by
    have v := smeared_variance b hd hc avg (B q i j) (hx q i) (A i j)
    exact ⟨v.1, v.2.trans_lt (est q i j)⟩
  filter_upwards [hc, nonsingular Y A det bounds] with a c ⟨q, hq⟩
  have con (i j : Fin d) : Continues (D.F a).theory
      ![M.read (W q i), M.T.der 0 (M.read (V q j))] (U q a i j) := by
    have r := c 2 (B q i j)
    have e : (fun k => M.read (B q i j k)) = ![M.read (W q i), M.T.der 0 (M.read (V q j))] := by
      funext k
      fin_cases k <;> simp [B, ← b.der]
    rwa [e] at r
  suffices d + finrank ℂ ↥(stationary M (D.F a) ⊓ Label.dim n) ≤
      d + finrank ℂ ↥(freeNull ⊓ Label.dim n) from Nat.le_of_add_le_add_left this
  refine le_trans (stationary_rank (D.F a) n d (V q) ?_) size
  intro c z
  apply Matrix.eq_zero_of_mulVec_eq_zero hq
  funext i
  change ∑ j, (∫ z : Fin 2 → E4, U q a i j (euclid z) * ∏ k, x q i k (z k)) * c j = 0
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
    (smeared_relation (T := (D.F a).theory) (V := fun j => M.T.der 0 (M.read (V q j)))
      (W := M.read (W q i)) (F := U q a i) (c := c) (con i) z (hx q i))

#print axioms PhysicalSector.smeared_rank_ae
end PhysicalSector
