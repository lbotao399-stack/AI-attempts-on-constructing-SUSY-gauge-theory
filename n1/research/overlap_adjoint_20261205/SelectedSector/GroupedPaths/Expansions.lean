import GroupedPaths.ProjectedInverse
import GroupedPaths.BlockCosts

/-! An exhibited bound is a single family of paths over the whole chart. All signed identities are pointwise on that same chart. No infimum over decompositions is used. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω l m n : Type} {α : ℝ} [Fintype l] [Fintype m] [Fintype n]
    {a b : ℝ}

def Admits (α : ℝ) (f : Ω → Matrix m n ℂ) (a : ℝ) : Prop :=
  ∃ A : Paths Ω α m n, A.both a ∧ ∀ x, A.read x = f x

variable {f g : Ω → Matrix m n ℂ}

theorem Paths.both_mono {A : Paths Ω α m n} (h : A.both a) (e : a ≤ b) : A.both b :=
  ⟨fun i => (h.1 i).trans e, fun j => (h.2 j).trans e⟩

theorem Admits.mono (h : Admits α f a) (e : a ≤ b) : Admits α f b := by
  obtain ⟨A,c,t⟩ := h
  exact ⟨A, Paths.both_mono c e, t⟩

theorem Admits.congr (h : Admits α f a) (e : ∀ x, f x = g x) : Admits α g a :=
  funext e ▸ h

theorem Admits.add (h : Admits α f a) (k : Admits α g b) (ha : 0 ≤ α) :
    Admits α (fun x => f x + g x) (a+b) := by
  obtain ⟨A,c,t⟩ := h
  obtain ⟨B,d,u⟩ := k
  refine ⟨A.add B, Paths.add_both c d, fun x => ?_⟩
  rw [Paths.add_read _ _ ha, t, u]

theorem Admits.neg (h : Admits α f a) (ha : 0 ≤ α) :
    Admits α (fun x => -f x) a := by
  obtain ⟨A,c,t⟩ := h
  refine ⟨A.scale (-1), ?_, fun x => ?_⟩
  · simpa only [Paths.both, Paths.cap, Paths.row, Paths.transpose_price, Paths.scale_price,
      norm_neg, norm_one, one_smul] using c
  · rw [Paths.scale_read _ _ ha, t, neg_one_smul]

theorem Admits.sub (h : Admits α f a) (k : Admits α g b) (ha : 0 ≤ α) :
    Admits α (fun x => f x - g x) (a+b) :=
  (h.add (k.neg ha) ha).congr (fun _ => (sub_eq_add_neg _ _).symm)

theorem Admits.mul {u : Ω → Matrix l m ℂ} (h : Admits α u a) (k : Admits α f b)
    (ha : 0 ≤ α) (pa : 0 ≤ a) (pb : 0 ≤ b) :
    Admits α (fun x => u x * f x) (a*b) := by
  obtain ⟨A,c,t⟩ := h
  obtain ⟨B,d,v⟩ := k
  refine ⟨A.mul B, Paths.mul_both pa pb c d, fun x => ?_⟩
  rw [Paths.mul_read _ _ ha, t, v]

theorem Admits.unit [DecidableEq n] : Admits α (fun _ : Ω => (1 : Matrix n n ℂ)) 1 :=
  ⟨Paths.unit, Paths.unit_both, Paths.unit_read⟩

theorem Admits.adjoint (h : Admits α f a) :
    Admits α (fun x => (f x).conjTranspose) a := by
  obtain ⟨A,c,t⟩ := h
  refine ⟨A.adjoint, Paths.adjoint_both c, fun x => ?_⟩
  rw [Paths.adjoint_read, t]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Admits
#print axioms XuGap.GroupedPaths.Paths.both_mono
#print axioms XuGap.GroupedPaths.Admits.mono
#print axioms XuGap.GroupedPaths.Admits.congr
#print axioms XuGap.GroupedPaths.Admits.add
#print axioms XuGap.GroupedPaths.Admits.neg
#print axioms XuGap.GroupedPaths.Admits.sub
#print axioms XuGap.GroupedPaths.Admits.mul
#print axioms XuGap.GroupedPaths.Admits.unit
#print axioms XuGap.GroupedPaths.Admits.adjoint
