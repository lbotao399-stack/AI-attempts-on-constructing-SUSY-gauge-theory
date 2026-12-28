import XuGap.ActualNativeFockCount
import XuGap.ActualNativeFockWord
namespace XuGap.ActualNativeFockSelection
noncomputable section
open scoped BigOperators
open XuGap.MagneticFock947 XuGap.ActualNativeFockWord XuGap.ActualNativeFockCount

/-- A branch records whether a creator belongs to the missing-mode
projection. The flag is irrelevant on a remover (we keep it false). -/
structure BranchSlot (n:ℕ) where
  creator:Bool
  small:Bool
  vector:Fin n→ℂ

def BranchSlot.action {n:ℕ} (s:BranchSlot n):Bool×(Fin n→ℂ):=(s.creator,s.vector)
def BranchSlot.usesMissing {n:ℕ} (s:BranchSlot n):Bool:=s.creator && s.small

def branchCount {n:ℕ} (w:List (BranchSlot n)):ℕ :=
  (w.filter BranchSlot.usesMissing).length

theorem branch_support {n:ℕ} (E:Finset (Fin n)) (w:List (BranchSlot n))
    (f:Fock n) (hf:countBounded E 0 f)
    (houtside:∀ s∈w,s.creator=true→s.small=false→∀ i∈E,s.vector i=0):
    countBounded E (branchCount w) (vectorWord (w.map BranchSlot.action) f):=by
  induction w with
  | nil=>simpa [branchCount,vectorWord] using hf
  | cons s w ih=>
      have hrec:=ih (fun ss hss=>houtside ss (List.mem_cons_of_mem _ hss))
      cases hcr:s.creator <;> cases hsm:s.small
      · simpa [branchCount,BranchSlot.usesMissing,hcr,hsm,vectorWord,BranchSlot.action,actVector] using
          countBounded_annihilate E (branchCount w) s.vector _ hrec
      · simpa [branchCount,BranchSlot.usesMissing,hcr,hsm,vectorWord,BranchSlot.action,actVector] using
          countBounded_annihilate E (branchCount w) s.vector _ hrec
      · simpa [branchCount,BranchSlot.usesMissing,hcr,hsm,vectorWord,BranchSlot.action,actVector] using
          countBounded_create_outside E (branchCount w) s.vector
            (houtside s (List.mem_cons_self) hcr hsm) _ hrec
      · simpa [branchCount,BranchSlot.usesMissing,hcr,hsm,vectorWord,BranchSlot.action,actVector] using
          countBounded_create E (branchCount w) s.vector _ hrec

theorem fully_occupied_count {n:ℕ} (E:Finset (Fin n)) (o:Occupation n)
    (ho:∀ i∈E,o i=true):occupiedCount E o=E.card:=by
  unfold occupiedCount
  calc
    _=∑ _i∈E,(1:ℕ):=by
      apply Finset.sum_congr rfl
      intro i hi
      simp [ho i hi]
    _=_:=by simp

theorem branch_zero_if_too_few {n:ℕ} (E:Finset (Fin n)) (w:List (BranchSlot n))
    (f:Fock n) (hf:countBounded E 0 f)
    (houtside:∀ s∈w,s.creator=true→s.small=false→∀ i∈E,s.vector i=0)
    (o:Occupation n) (ho:∀ i∈E,o i=true) (hk:branchCount w<E.card):
    vectorWord (w.map BranchSlot.action) f o=0:=by
  apply branch_support E w f hf houtside o
  rwa [fully_occupied_count E o ho]

end
end XuGap.ActualNativeFockSelection
#print axioms XuGap.ActualNativeFockSelection.branch_support
#print axioms XuGap.ActualNativeFockSelection.fully_occupied_count
#print axioms XuGap.ActualNativeFockSelection.branch_zero_if_too_few
