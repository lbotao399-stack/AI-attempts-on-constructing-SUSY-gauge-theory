import RetainedPaths.LengthSplit
import RetainedPaths.ResolutionLimit

/-! A long send stores a partner and a path. It consumes the receiving slot in its zero short class. A short pair uses equal short classes. No receiving slot has a second independent path label. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)

abbrev sends (P : Paths Ω α (Fin n) Y) (k : ℕ) (i : Fin n) :=
  Σ j, ↥(longClass (P.get i j) (k+1))

abbrev label (i : Fin n) := Fin (k+1) ⊕ (sends A k i ⊕ sends C k i)

theorem nonemptyLabel (i : Fin n) : Nonempty (label A C k i) := ⟨Sum.inl 0⟩

def openTag (i : Fin n) (y : Y) : parts (A.get i y) k → label A C k i :=
  Sum.elim Sum.inl (fun p => Sum.inr (Sum.inl ⟨y,p⟩))

def pairTag (i j : Fin n) :
    parts (C.get i j) k → label A C k i × label A C k j :=
  Sum.elim (fun r => (Sum.inl r,Sum.inl r)) (fun p => (Sum.inr (Sum.inr ⟨j,p⟩), Sum.inl 0))

theorem open_injective (i : Fin n) (y : Y) : Function.Injective (openTag A C k i y) := by
  rintro (s | p) (t | q) <;> simp [openTag]

theorem pair_injective (i j : Fin n) : Function.Injective (pairTag A C k i j) := by
  rintro (s | p) (t | q) <;> simp [pairTag]

def shortTag {i : Fin n} : label A C k i → Option (Fin (k+1)) :=
  Sum.elim some (fun _ => none)

def openRead [DecidableEq Y] (x : Ω) (i : Fin n) (y : Y) : label A C k i → ℂ :=
  Sum.elim (fun r => layer (A.get i y) x r.val)
    (Sum.elim (fun p => if y = p.1 then (A.get i p.1).value x p.2.val else 0) (fun _ => 0))

def pairRead (x : Ω) (i j : Fin n) : label A C k i → label A C k j → ℂ :=
  Sum.elim (fun r t => if shortTag A C k t = some r then layer (C.get i j) x r.val else 0)
    (Sum.elim (fun _ _ => 0) (fun p t =>
       if j = p.1 ∧ shortTag A C k t = some 0 then (C.get i p.1).value x p.2.val else 0))

theorem open_sum [DecidableEq Y] (ha : 0 ≤ α) (x : Ω) (i : Fin n) (y : Y) :
    HasSum (openRead A C k x i y) (A.read x i y) := by
  refine ((open_injective A C k i y).hasSum_iff ?_).mp ?_
  · rintro (s | (⟨z,p⟩|q)) hn
    · exact (hn ⟨Sum.inl s,rfl⟩).elim
    · by_cases e : y = z
      · subst z
        exact (hn ⟨Sum.inr p,rfl⟩).elim
      · simp [openRead,e]
    · rfl
  · have he : openRead A C k x i y ∘ openTag A C k i y = partValue (A.get i y) k x := by
      funext z
      cases z <;> simp [openRead,openTag,partValue]
    rw [he]
    exact parts_exact _ _ ha x

theorem pair_sum (ha : 0 ≤ α) (x : Ω) (i j : Fin n) :
    HasSum (fun t : label A C k i × label A C k j => pairRead A C k x i j t.1 t.2)
      (C.read x i j) := by
  refine ((pair_injective A C k i j).hasSum_iff ?_).mp ?_
  · rintro ⟨s,t⟩ hn
    rcases s with r | (p | ⟨l,q⟩)
    · rcases t with t|t
      · by_cases e : t = r
        · subst t
          exact (hn ⟨Sum.inl r,rfl⟩).elim
        · simp [pairRead,shortTag,e]
      · simp [pairRead,shortTag]
    · rfl
    · rcases t with t|t
      · by_cases e : j = l ∧ t = 0
        · obtain ⟨rfl,rfl⟩ := e
          exact (hn ⟨Sum.inr q,rfl⟩).elim
        · simp only [pairRead,Sum.elim_inr,shortTag,Sum.elim_inl,Option.some.injEq,if_neg e]
      · simp [pairRead,shortTag]
  · have he : (fun t : label A C k i × label A C k j => pairRead A C k x i j t.1 t.2)
        ∘ pairTag A C k i j = partValue (C.get i j) k x := by
      funext z
      cases z <;> simp [pairRead,pairTag,partValue,shortTag]
    rw [he]
    exact parts_exact _ _ ha x

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.sends
#print axioms XuGap.RetainedPaths.label
#print axioms XuGap.RetainedPaths.nonemptyLabel
#print axioms XuGap.RetainedPaths.openTag
#print axioms XuGap.RetainedPaths.pairTag
#print axioms XuGap.RetainedPaths.open_injective
#print axioms XuGap.RetainedPaths.pair_injective
#print axioms XuGap.RetainedPaths.shortTag
#print axioms XuGap.RetainedPaths.openRead
#print axioms XuGap.RetainedPaths.pairRead
#print axioms XuGap.RetainedPaths.open_sum
#print axioms XuGap.RetainedPaths.pair_sum
