import PhysicalComparison.Square

/-! Localize the boundary estimate to the union of positive bond keys. The union does not change the four occurrences in a given perimeter. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open PatchGap (Plaquette)
open FrameComparison (boundary)
open scoped Classical
variable {m : ℕ} [NeZero m] (s : Finset (Plaquette m))

def edges (q : Plaquette m) : Finset (Link m) :=
  {(q.1,q.2.val.1),(advance q.1 q.2.val.1,q.2.val.2),
    (q.1,q.2.val.2),(advance q.1 q.2.val.2,q.2.val.1)}

def bonds := s.biUnion edges

theorem bond_count : (bonds s).card ≤ s.card * 4 := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum (fun q (_ : q ∈ s) => show (edges q).card ≤ 4 from
    Finset.card_le_four)).trans ?_
  simp

def mask {I : Type} (t : Finset I) (v : I → ℝ) (i : I) := if i ∈ t then v i else 0

theorem mask_sq {I : Type} [Fintype I] (t : Finset I) (v : I → ℝ) :
    ∑ i, mask t v i ^ 2 = ∑ i ∈ t, v i ^ 2 := by
  simp [mask,ite_pow]

theorem same (v : Link m → ℝ) {q : Plaquette m} (hq : q ∈ s) :
    perimeter (mask (bonds s) v) q = perimeter v q := by
  have a (e) (he : e ∈ edges q) : mask (bonds s) v e = v e :=
    if_pos (Finset.mem_biUnion.mpr ⟨q,hq,he⟩)
  unfold perimeter boundary
  rw [a _ (by simp [edges]),a _ (by simp [edges]),a _ (by simp [edges]),a _ (by simp [edges])]

theorem localized (v : Link m → ℝ) :
    ∑ q ∈ s, perimeter v q ^ 2 ≤ 24 * ∑ e ∈ bonds s, v e ^ 2 := by
  have a := noise_sq (mask (bonds s) v)
  rw [mask_sq] at a
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_univ_sum_of_nonneg
    (s:=s) (fun q => sq_nonneg (perimeter (mask (bonds s) v) q))).trans a)
  exact Finset.sum_congr rfl fun q hq => by rw [same s v hq]

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.edges
#print axioms XuGap.PhysicalComparison.bonds
#print axioms XuGap.PhysicalComparison.bond_count
#print axioms XuGap.PhysicalComparison.mask
#print axioms XuGap.PhysicalComparison.mask_sq
#print axioms XuGap.PhysicalComparison.same
#print axioms XuGap.PhysicalComparison.localized
