import PairedWords.NoCross
import PairedWords.WickOrder

/-! Compare a product of individually ordered polynomials with a product of centered columns in the same matrix element. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {S T : Set (Site n)}

theorem order_product (h : Disjoint S T) {P Q : Obs n} (hp : P ∈ localized S)
    (hq : Q ∈ localized T) : order (P*Q) = order P * order Q := by
  induction hp using Submodule.span_induction with
  | mem p ha =>
    obtain ⟨p,hp,rfl⟩ := ha
    induction hq using Submodule.span_induction with
    | mem q hb =>
      obtain ⟨q,hq,rfl⟩ := hb
      rw [← mon_append,order_mon,order_mon,order_mon,order_split h p q hp hq]
    | zero => simp
    | add x y _ _ a b => simp only [mul_add,map_add,a,b]
    | smul c x _ a => simp only [mul_smul_comm,map_smul,a]
  | zero => simp
  | add x y _ _ a b => simp only [add_mul,map_add,a,b]
  | smul c x _ a => simp only [smul_mul_assoc,map_smul,a]

variable {J : Type} {s : J → Set (Site n)} {P : J → Obs n} {w : List J}

theorem local_list (hp : ∀ j ∈ w, P j ∈ localized S) :
    (w.map P).prod ∈ localized S := by
  induction w with
  | nil => exact local_one S
  | cons j w ih => exact local_product (hp j (by simp)) (ih fun k hk => hp k (by simp [hk]))

theorem split_order (hp : ∀ j ∈ w, P j ∈ localized (s j))
    (hs : w.Pairwise (fun a b => Disjoint (s a) (s b))) :
    order (w.map P).prod = (w.map (fun j => order (P j))).prod := by
  induction w with
  | nil =>
    have e : order (1 : Obs n) = 1 := by rw [← mon_nil,order_mon,orderWord,mon_nil]
    simpa using e
  | cons j w ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hs
    have u : (w.map P).prod ∈ localized (s j)ᶜ := by
      apply local_list
      intro k hk
      exact local_raise (fun _ hv hu => Set.disjoint_left.mp (h1 k hk) hu hv) (hp k (by simp [hk]))
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,
      order_product disjoint_compl_right (hp j (by simp)) u,ih (fun k hk => hp k (by simp [hk])) h2]

open TwistedVacuum
theorem separated_reading {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (F : Fermions (Slot n) A) (h : Filled F occupation)
    (hp : ∀ j ∈ w, P j ∈ localized (s j)) (hs : w.Pairwise (fun a b => Disjoint (s a) (s b)))
    (R : A) :
    F.vacuum (readObs F true (w.map (fun j => order (P j))).prod * R) =
    F.vacuum (readObs F false (w.map P).prod * R) := by
  rw [← split_order hp hs,contact_reading F h]

#print axioms PairedWords.order_product
#print axioms PairedWords.local_list
#print axioms PairedWords.split_order
#print axioms PairedWords.separated_reading

end PairedWords
end
