import SectorGap.BlockPieces

/-!
# Exact comparison on an arbitrary list of factors

All contractions concern letters in one field. The result holds in
the free algebra at every gauge configuration, before integration.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Wick
variable {n : ℕ} [NeZero n] (U : Config n) (x : Site n)

theorem erase_site (p : Factor) (l : List Factor)
    (h : ∀ q ∈ l, Compatible n p.1 q.1) :
    site U x (erase p (word l)) = action U x p (site U x (word l)) := by
  induction l with
  | nil =>
    rw [word_nil,erase,remove_one,map_zero,map_one]
    rcases p with ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),a⟩ <;> simp [action,hit_one]
  | cons q l ih =>
    have k := ih (fun r e => h r (List.mem_cons_of_mem _ e))
    rw [word_cons,erase_cons,map_add,map_smul,map_smul,map_mul,map_mul,site_factor,k]
    exact (action_cons U x (p := p) (q := q) (h q List.mem_cons_self) _).symm

theorem erase_site_pieces (p : Factor) {l : List Factor}
    (h : ∀ q ∈ l, Compatible n p.1 q.1) (P : Raw) (e : P ∈ pieces l) :
    site U x (erase p P) = action U x p (site U x P) := by
  unfold pieces at e
  induction e using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u,k,rfl⟩ := ha
    exact erase_site U x p u fun q m => h q (k.subset m)
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add,ha,hb]
  | smul c a _ ha => simp only [map_smul,ha]

def Allowed (n : ℕ) (l : List Factor) : Prop :=
  l.Pairwise (fun p q => Compatible n p.1 q.1)

def allowedSpace (n : ℕ) := Submodule.span ℂ {Q | ∃ l, Allowed n l ∧ Q = word l}

theorem build_site (l : List Factor) (h : Allowed n l) :
    order (site U x (build l)) = site U x (word l) := by
  induction l with
  | nil => rw [build,word_nil,map_one,empty]
  | cons p l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    rw [build,create,map_add,map_mul,site_factor,
      erase_site_pieces U x p a _ (pieces_build l),ordered_action,ih b,
      word_cons,map_mul,site_factor]

theorem correct_site (P : Raw) (h : P ∈ allowedSpace n) :
    order (site U x (correct P)) = site U x P := by
  unfold allowedSpace at h
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,d,rfl⟩ := ha
    rw [correct_word,build_site U x l d]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add,ha,hb]
  | smul c a _ ha => simp only [map_smul,ha]

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.erase_site
#print axioms SectorGap.LocalOrder.Wick.erase_site_pieces
#print axioms SectorGap.LocalOrder.Wick.build_site
#print axioms SectorGap.LocalOrder.Wick.correct_site
