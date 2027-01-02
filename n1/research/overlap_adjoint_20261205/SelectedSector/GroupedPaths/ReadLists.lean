import GroupedPaths.GeometricPaths

/-! A read list may repeat a stored coordinate. The length budget allows the direct route in a grouped subtraction as well as the two paths being compared. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

variable {Ω Link Value I J K : Type} {α : ℝ} {U : Ω → Link → Value}

def Entry.reads (U : Ω → Link → Value) (A : Entry Ω α) : Prop :=
  ∀ p : A.Path, ∃ l : List Link, (l.length : ℝ) ≤ 2*A.length p ∧
    ∀ u v, (∀ k ∈ l, U u k = U v k) → A.value u p = A.value v p

theorem Entry.reads.empty : (Entry.empty Ω α).reads U :=
  fun p => nomatch p

theorem Entry.reads.constant (z : ℂ) : (Entry.constant Ω α z).reads U :=
  fun _ => ⟨[], by simp [Entry.constant], fun _ _ _ => rfl⟩

theorem Entry.reads.concat {A B : Entry Ω α} (a : A.reads U) (b : B.reads U) :
    (A.concat B).reads U := by
  rintro ⟨p,q⟩
  obtain ⟨l,cl,hl⟩ := a p
  obtain ⟨r,cr,hr⟩ := b q
  refine ⟨l++r, ?_, fun u v h => ?_⟩
  · simp only [List.length_append, Nat.cast_add, Entry.concat, mul_add]
    exact add_le_add cl cr
  · exact congrArg₂ (· * ·) (hl u v (fun k hk => h k (List.mem_append_left _ hk)))
      (hr u v (fun k hk => h k (List.mem_append_right _ hk)))

theorem Entry.reads.collect {A : I → Entry Ω α} (a : ∀ i, (A i).reads U)
    (s : Summable (fun i => (A i).total)) : (Entry.collect A s).reads U :=
  fun p => a p.1 p.2

theorem Entry.reads.combine {A B : Entry Ω α} (a : A.reads U) (b : B.reads U) :
    (A.combine B).reads U := by
  rintro (p|p)
  · exact a p
  · exact b p

def Paths.reads (U : Ω → Link → Value) (A : Paths Ω α I J) : Prop :=
  ∀ i j, (A.get i j).reads U

theorem Paths.reads.mul [Fintype J] {A : Paths Ω α I J} {B : Paths Ω α J K}
    (a : A.reads U) (b : B.reads U) : (A.mul B).reads U :=
  fun i k => Entry.reads.collect (fun j => (a i j).concat (b j k)) (hasSum_fintype _).summable

theorem Paths.reads.add {A B : Paths Ω α I J} (a : A.reads U) (b : B.reads U) :
    (A.add B).reads U := fun i j => (a i j).combine (b i j)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Entry.reads
#print axioms XuGap.GroupedPaths.Entry.reads.empty
#print axioms XuGap.GroupedPaths.Entry.reads.constant
#print axioms XuGap.GroupedPaths.Entry.reads.concat
#print axioms XuGap.GroupedPaths.Entry.reads.collect
#print axioms XuGap.GroupedPaths.Entry.reads.combine
#print axioms XuGap.GroupedPaths.Paths.reads
#print axioms XuGap.GroupedPaths.Paths.reads.mul
#print axioms XuGap.GroupedPaths.Paths.reads.add
