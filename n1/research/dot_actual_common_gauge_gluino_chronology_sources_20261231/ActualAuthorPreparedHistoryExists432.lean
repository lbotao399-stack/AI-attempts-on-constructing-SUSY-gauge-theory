import ActualAuthorPreparedHistoryCharged432

/-! Exact strengthening of the original Paper.history_exists:
retain the existing Parcel.send.Exact witness, which the public
statement discards. All source choices, hypotheses and physical
laws are unchanged. Native replay on pinned author tree pending. -/
noncomputable section
set_option maxRecDepth 3000
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale
  YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.CF.Cloak YM.Tree Filter Finset
open YM.Push.SectorMeasure (Chi)
open YM.Pressure (temp)
open scoped Topology

theorem actualPreparedHistoryExists432 (P : Setting) :
    ∃ (x₀ : ℝ) (E : Set ℝ), E.Countable ∧ P.genesis ≤ x₀ ∧
      ∀ x (h : P.genesis ≤ x), x₀ ≤ x → x ∉ E →
      ∃ m₀ : ℕ, ∀ M : ℕ+, m₀ ≤ M → ∀ k,
        ∃ H : History (P.withCoupling x h) (M*P.M) k,
          H.steps.Prepared P.P P.delay := by
  obtain ⟨E,hE⟩ := tone_countable P.R.L
  obtain ⟨z,M₁,hz,hm⟩ := grant_music P.V P.W
  have hu := usable P.V P.W P.J (N0:=P.N0) (D:=P.δ) (d0:=P.delay) P.app.post P.app.earns @hm
  obtain ⟨y,hy⟩ := eventually_atTop.mp hu
  refine ⟨max (max y E) P.genesis,_,hE,le_max_right _ _,fun x h hx hn => ?_⟩
  have t : Toned P.R.L x := by
    by_contra t
    exact hn ⟨((le_max_right _ _).trans (le_max_left _ _)).trans hx,t⟩
  obtain ⟨T,w⟩ := hy x (((le_max_left _ _).trans (le_max_left _ _)).trans hx) t
  refine ⟨T.q+P.J.h+61,fun M hM k => ?_⟩
  have pM : 0<P.M.val := P.M.property
  have big : M.val ≤ (M*P.M).val := Nat.le_mul_of_pos_right _ pM
  have hM' : T.q+P.J.h+61 ≤ M.val := hM
  have ht : T.q ≤ (M*P.M).val := by omega
  have hl : 61 ≤ (M*P.M).val := by omega
  obtain ⟨S,hS⟩ := cape_exists (V:=P.V) (W:=P.W) (J:=P.J)
    (q:=Chi.canonical) (B:=P.block) (m:=M) (by omega)
  have small := w.native (M*P.M) ht
  have freq (i : ℕ) : Frequency P.R.L (cell (M*P.M) P.block P.R.L i)
      (commonQ P.R P.block (M*P.M) i) := by
    have hf := commonFreq (R:=P.R) (B:=P.block) (m:=M*P.M)
      (k:=0) (n:=i) (n':=i) small le_rfl
    have e : rung P.R (M*P.M) 0 = M*P.M := by
      apply Subtype.ext
      change (M*P.M).val*(P.R.L^0).val=_
      simp only [PNat.pow_coe, pow_zero]
      exact Nat.mul_one _
    rwa [e] at hf
  have bon := actual_can (h:=P.h) (ht:=ht) w hS hl freq k
  obtain ⟨b,hb⟩ := Branch.existsSolve P.H bon (z:=0) (by
    rw [abs_zero]
    exact Branch.Rx_pos (w.walk.prices _ le_rfl).grade)
  obtain ⟨X,e⟩ := Parcel.send ht bon P.H hb
  refine ⟨⟨⟨T,⟨ht,hl⟩,⟨w.walk.late,(w.walk.prices _ le_rfl).grade⟩,
     S,hS,fun j => ⟨w.walk.pole j,w.walk.isle j⟩,_,freq⟩,_,X⟩,?_⟩
  exact ⟨bon,b,hb,e⟩

end Paper
#print axioms Paper.actualPreparedHistoryExists432
