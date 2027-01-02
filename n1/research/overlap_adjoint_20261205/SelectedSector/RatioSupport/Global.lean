import RatioSupport.Envelope

/-! The same envelope is summable after a prescribed-site hit and the exact connected-cover weight. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {x y z : Site m} {r H : ℕ}
variable {G : Type} (cell : G → Site m)
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix
open WindowJets (Geometry Bounds decay)
variable {I Γ : Type} {σ α τ u a b M B L D K : ℝ} {A : Matrix G G ℝ}
variable (loc : I ↪ G) {S P : ℝ}
variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] {V : ℝ}

theorem global (hL : 0 ≤ L) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (geo : Geometry (separation cell)) (hS : 0 ≤ S)
    (shell : ∀ i, ∑ j, Real.exp (-(σ/4)*separation cell i j) ≤ S)
    (vol : (∑ i, Real.exp (-τ*nativeSupDist y (cell (loc i)))) ≤ V)
    (hal : 0 ≤ α) (ht : 0 ≤ τ) (hr : 0 < r)
    (large : α ≤ (σ/4-τ) * r) (small : Real.exp (α*tilesPerRead H)*b*S ≤ 1/2) :
    let p := envelope cell loc σ L P a b
    Summable (hit cell H r loc y α p) ∧ (∑' q, hit cell H r loc y α p q) ≤
      Real.exp (τ*H*r) * (V * front (α*tilesPerRead H) L P a b S) := by
  have hp := nn (σ:=σ) cell loc hL hP ha hb
  refine all cell loc _ hp hal ht hr large (front_nn hL hP ha hb hS) ?_ vol
  intro J _ lab i
  have h := charge cell loc _ hp hP (L:=L) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl)
    lab geo ha hb hS shell (small.trans_lt (by norm_num)) i
  exact h.trans (half small hP ha hb hS)

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem reduce (p : RatioLabel G I → ℝ) (hn : ∀ q, 0 ≤ p q)
    {b : RatioLabel G I → ℝ} (le : ∀ q, p q ≤ b q)
    (w : Summable (hit cell H r loc y α b)) :
    Summable (hit cell H r loc y α p) ∧
      (∑' q, hit cell H r loc y α p q) ≤ ∑' q, hit cell H r loc y α b q := by
  have h (q) : hit cell H r loc y α p q ≤ hit cell H r loc y α b q := by
    unfold hit
    split
    · exact mul_le_mul_of_nonneg_left (le q) (Real.exp_nonneg _)
    exact le_rfl
  have v := Summable.of_nonneg_of_le (hit_nn cell loc p hn) h w
  exact ⟨v,v.tsum_le_tsum h w⟩

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.global
#print axioms XuGap.RatioSupport.reduce
