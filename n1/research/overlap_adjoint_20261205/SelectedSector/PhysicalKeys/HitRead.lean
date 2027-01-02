import PhysicalKeys.Reading
import PhysicalKeys.Hit

/-! The same quarter reserve remains after the global signed output sum. Its price is the independent positive vertex majorant. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths OccupiedCover
variable {Ω Y I : Type} {N : ℕ} {α s q B R h η : ℝ} {d : I → ℕ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : ∀ i, Fin (d i) ↪ Fin N)

open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {a L m : ℕ} [NeZero m] [NeZero L] (root : I → Site (L*m)) (old : I → Finset (Site (L*m)))
    {U : Ω → ActualFiniteSU2OverlapU01.Config (L*m)}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m)}
    {Z : Y → ActualFiniteSU2OverlapU01.Site (L*m)} {D : letter A C k → chains (L*m)}
variable [Fintype Y] [LinearOrder Y] {δ : ℝ}
    (g : assigned A C k U X Z a D)
    (o : Index) (H j b : ℕ) (z : Site m)
    (pp : 0 ≤ δ) (large : 2*δ*(tileCount H:ℝ) ≤ L)
    (pos : 0 < b) (ma : a ≤ 2*b) (hη : 0 ≤ η)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
variable (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2)) (sq : squareRows C.price q)

variable (c : Ω → I → ℂ)

def residual (t : roster A C k key s q h) :=
  Real.exp (∑ i, remainder A C k (selection A C k key t i))

omit [Fintype Y] [LinearOrder Y] in
theorem residual_pos (t : roster A C k key s q h) :
    0 < residual A C k key t := Real.exp_pos _

include g in
theorem paid_read (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (sq : squareRows C.price q)
    (t : roster A C k key s q h) (x : Ω) :
    (∑ y, residual A C k key t * ‖payload A C k key c t y x‖) ≤
      net A C k key D (fun i => ‖c x i‖) t := by
  rw [net,le_div_iff₀ (Real.exp_pos _),Finset.sum_mul]
  refine (Finset.sum_le_sum fun y _ => ?_).trans (charged A C k key c ha hh hs o sq t x)
  rw [mul_comm _ (Real.exp _),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have e := reserve_le A C k (key t.1) g (selection A C k key t)
  rw [reserved,Nat.cast_sum,Real.exp_add] at e
  exact e

include g pp large pos ma hη base occ ha pr cap hs hb cut op p sq in
theorem reading_hit (pay : anchorPay root old c a (widthCost s q 1 B/R^3) η d)
    (x : Ω) (v : Finset (roster A C k key (s/R^3) q h)) :
    (∑ t ∈ v, ∑ y, (hit A C k key old o H j b a z δ X D t * residual A C k key t) *
      ‖payload A C k key c t y x‖) ≤ hitCost L b H j δ η := by
  have e := vertex_hit A C k key root old g o H j b z pp large pos ma hη base occ
    ha pr cap hs hb cut op p (fun i => ‖c x i‖) (fun _ => norm_nonneg _) (pay x) v
  refine (Finset.sum_le_sum fun t _ => ?_).trans e
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (paid_read A C k key g c ha ((pow_pos pr 3).trans_le cap)
    (div_nonneg hs (pow_nonneg pr.le _)) op sq t x) (hitWeight_nn _ _ _ _ _ _)

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.residual
#print axioms XuGap.PhysicalKeys.residual_pos
#print axioms XuGap.PhysicalKeys.paid_read
#print axioms XuGap.PhysicalKeys.reading_hit
