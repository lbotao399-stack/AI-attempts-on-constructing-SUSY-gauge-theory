import ExactContacts.JetMatrix
import ExactContacts.JetNull
import LatticeDag.Split.Fields.Glue1

/-!
# Limiting rows from the prescribed iterated estimates

The large torus at zero mass need only have the iterated small
error of the original mass comparison. No cutoff limit at each
fixed period is inferred from this error.
-/

noncomputable section
open Filter Module GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi
namespace ExactContacts.Jet

variable {V I : Type} [AddCommGroup V] [Module ℂ V]

def Reads (F : I → ℕ → ℕ → Dual ℂ V) (A : I → Dual ℂ V) :=
  ∀ i x, Tiny fun j N => F i j N x - A i x

variable {F : I → ℕ → ℕ → Dual ℂ V} {A : I → Dual ℂ V}

theorem Reads.zero_iff (a : Reads F A) (i : I) (x : V) :
    A i x = 0 ↔ Tiny fun j N => F i j N x := by
  refine ⟨fun h => (a i x).congr (fun j N => by rw [h,sub_zero]),fun h => ?_⟩
  exact Split.const_eq (a i x) (h.congr fun _ _ => (sub_zero _).symm)

theorem Reads.unique {B : I → Dual ℂ V} (a : Reads F A) (b : Reads F B) : A = B :=
  funext fun i => LinearMap.ext fun x => Split.const_eq (a i x) (b i x)

theorem read_limit
    (h : ∀ i x, ∃ c, Tiny fun j N => F i j N x - c) : ∃ A, Reads F A := by
  choose a q using h
  refine ⟨fun i => { toFun := a i, map_add' := ?_, map_smul' := ?_ },q⟩
  · intro x y
    exact Split.const_eq (q i (x+y)) (((q i x).add (q i y)).congr fun j N => by
      rw [map_add]; abel)
  intro c x
  exact Split.const_eq (q i (c • x)) ((Split.Tiny.smul (q i x) c).congr fun j N => by
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,mul_sub])

structure Context (sep : List Test → Prop) where
  left : Xi.Word Label
  right : Xi.Word Label
  test : Test
  allowed : sep (tests left ++ test :: tests right)

theorem Context.fits {sep : List Test → Prop} (w : Context sep) (V : Label) :
    sep (tests (w.left ++ (V,w.test) :: w.right)) := by
  simpa only [tests,List.map_append,List.map_cons] using w.allowed

end ExactContacts.Jet
