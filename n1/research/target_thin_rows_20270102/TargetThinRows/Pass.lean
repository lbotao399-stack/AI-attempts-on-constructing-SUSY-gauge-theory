import TargetThinRows.Pair

/-! Assemble both actual lattice estimates at once. The common scalar in the split need never be small. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ}

theorem Tower.pass {S : Tower E ν} {T : Experiment X.R E} {a : Costs}
    {K J : ℝ} {x : E} {v : Fin ν → ℂ}
    (hc : IsCutoff c) (hk : 0 ≤ K) (bound : Uniform 1 a.D a.Q a.r a.H K J)
    (prices : S.priced X c β m n T a)
    (hv : synthesis S.upper v = S.lift x)
    (ha : ‖v‖ ≤ K * ‖S.lift.toContinuousLinearMap‖) :
    actual X c β m n (row T x) T.spectator
      (level ν K a.C (ν*J)) (a.b + a.P) a.d := by
  obtain ⟨hy,hb,he,F,δ,reg,del,low⟩ := prices
  have hw := insert_tame X m n T.spectator
  obtain ⟨hr,z,br⟩ := raw_at (g := S.g) (R := S.rows) (F := F) hc hk hb hw del ha
  have ht : ∀ j, Tame (F.emit (S.rows j)) := fun j => (del j).1
  have bu := corrected_sum reg hc hw ht bound he S.price ha (fun j => (low j).1)
  have bu' := corrected_sum reg hc (tame_const _) ht bound he S.price ha (fun j => (low j).2)
  have bs := literal_split (x := x) (R := S.rows) (a := v) reg hv
  have finalBounds := TargetThinRows.compare ν (S.g.schedule.y_pos (S.last+1)) br bu bu'
  refine ⟨_,_,_,hr,recover_tame hr bs,bs,z,?_⟩
  rw [← hy]
  exact finalBounds

end
end TargetThinRows

#print axioms TargetThinRows.Tower.pass
