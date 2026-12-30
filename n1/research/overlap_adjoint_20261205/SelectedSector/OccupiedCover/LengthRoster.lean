import OccupiedCover.Length
import OccupiedCover.OneAnchor
import RetainedPaths.ReadCosts

/-! Select one system of covers on the active labels for both estimates. Short slots are included even when they contract internally. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths ActualFiniteSU2OverlapU01
variable {Ω K Y I : Type} {α h : ℝ} {d : I → ℕ} [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (d i) ↪ K) (k : ℕ)
    {a m : ℕ} [NeZero m] {U : Ω → Config m} {X : K → Site m} {Z : Y → Site m}

def lengthSum (t : labels A C key k h) :=
  ∑ i, travel (restrictOpen A (key t.1)) (restrictPair C (key t.1)) k (t.2.val i)

def shortEnough (a : ℕ) (D : ∀ t : labels A C key k h, Fin (d t.1) → chains m) :=
  ∀ t, ((∑ i, (D t i).size : ℕ):ℝ)*a ≤ 2*(d t.1:ℝ)*a + 2*lengthSum A C key k t

theorem roster (ha : 0 ≤ α) (hb : 0 < a) (e : 8*1 ≤ α*a)
    (hk : (k:ℝ)+1 ≤ α*a) (o : routes U X Z A) (p : routes U X X C) :
    ∃ D, recorded A C key k U X Z a h 1 D ∧ shortEnough A C key k a D := by
  have pos : 0 < α := lt_of_le_of_ne ha fun g => by
    rw [← g] at e
    norm_num at e
  have hx (t : labels A C key k h) :
      ∃ G, footprints U (X ∘ key t.1) Z a (α*a/8) t.2.val G :=
    cover_exists ha hb (by positivity) (by linarith) hk
      (A := restrictOpen A (key t.1)) (C := restrictPair C (key t.1))
      (fun i => o (key t.1 i)) (fun i j => p (key t.1 i) (key t.1 j)) t.2.val
  choose D hd using hx
  have q := show 8 ≤ α*a by simpa using e
  refine ⟨D,(fun t i => (cheap pos q (hd t i)).1),?_⟩
  intro t
  have money := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (cheap pos q (hd t i)).2)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at money
  rw [Nat.cast_sum,show 2*(d t.1:ℝ)*a = (d t.1:ℝ)*(2*a) by ring]
  exact money

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.lengthSum
#print axioms XuGap.OccupiedCover.shortEnough
#print axioms XuGap.OccupiedCover.roster
