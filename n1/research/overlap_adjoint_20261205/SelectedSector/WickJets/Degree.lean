import WickJets.Count
import WickJets.Unsplit

/-! Turn the exact placement count into the span moment required by the selected integral. This includes the empty term and all scalar vertices. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths GroupedPaths
variable {Ω X I Y : Type} {N n k : ℕ} {α s q h : ℝ}

open PhysicalKeys OccupiedCover ConnectedGas ActualNativeFaceSelectorBall851
variable [MeasurableSpace Ω] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K p : ℕ} {u : E} {D : ℝ}
variable {m l b : ℕ} [NeZero m] [NeZero l]
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)
    (old : I → Finset (Site (l*m))) (base : ∀ i, (old i).Nonempty)
    (G : letter A C k → chains (l*m))
    (t : Fin n → PhysicalKeys.roster A C k key s q h)

variable [Fintype Y] [LinearOrder Y]
    (c : Ω → I → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {U : Ω → ActualFiniteSU2OverlapU01.Config (l*m)}
    {X₀ : Fin N → ActualFiniteSU2OverlapU01.Site (l*m)}
    {Y₀ : Y → ActualFiniteSU2OverlapU01.Site (l*m)}
    (g : assigned A C k U X₀ Y₀ b G)
    (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s) (op : A.cap s) (sq : squareRows C.price q)
    (hd : 0 ≤ D)
variable (V : family A K u (D*((∑ i, (ConnectedGas.size A C k key old b G (t i):ℝ))+1)^p))
    (P : family C K u (D*((∑ i, (ConnectedGas.size A C k key old b G (t i):ℝ))+1)^p))
    (F : Coefficients c K u (D*((∑ i, (ConnectedGas.size A C k key old b G (t i):ℝ))+1)^p) w)

include base hw g ha hh hs op sq hd in
theorem degree :
    (∀ y z, ContDiff ℝ K (unsplit A C k V P key t c w F y z)) ∧
    ∀ z a j, j ≤ K →
      (∑ y, ‖iteratedFDeriv ℝ j (unsplit A C k V P key t c w F y z) a‖) ≤
        (D*((∑ i, (ConnectedGas.size A C k key old b G (t i):ℝ))+1)^(p+1))^j *
        (ConnectedGas.price (net A C k key G w) t / hold A C k key t) := by
  have pos : 0 ≤ (D*((∑ i, (ConnectedGas.size A C k key old b G (t i):ℝ))+1)^p) := by positivity
  obtain ⟨B,nn,cost,point⟩ := signed_price A C k V P ha pos hh hs op sq G g key t c w hw F
  refine ⟨fun y z => (point y z u).1,fun z a j hj => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ =>
    ((point y z a).enlarge (by positivity) (total_rate A C k key old base G t b p hd)
      (nn y) le_rfl).2 j hj

end
end XuGap.WickJets
#print axioms XuGap.WickJets.degree
