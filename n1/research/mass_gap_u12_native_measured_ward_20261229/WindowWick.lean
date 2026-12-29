import XuGap.WindowScalar
import XuGap.WardPassage

/-!
# One vacuum factor in the full measured Gaussian

The insertion may include both exterior multiplication and deletion.
The recurrence starts from the actual reading of the empty input.
It never normalizes by the value of that reading.
-/

noncomputable section
namespace XuGap.Measured.Window

variable {I R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

structure Contractions (T L : I → E →ₗ[R] E) (d : I → I → R)
    (ω : E →ₗ[R] R) (x : E) : Prop where
  read : ∀ i y, ω (T i y) = ω (L i y)
  cross : ∀ i j y, L i (T j y) = d i j • y - T j (L i y)
  stop : ∀ i, L i x = 0

variable {T L : I → E →ₗ[R] E} {d : I → I → R} {ω : E →ₗ[R] R} {x : E}

theorem Contractions.step (h : Contractions T L d ω x) (b : I → I → R) (i : I) (l : List I) :
    ω (packet T b (i :: l) x) =
      mark (fun j => d i j + b i j) (fun k => ω (packet T b k x)) l := by
  rw [packet_cons, map_add, h.read, packet_pass T b (d i) _ (h.cross i) l x,
    grade_pow R, h.stop, map_zero, smul_zero, add_zero, mark_map, mark_map, mark_sum_weight]

theorem Contractions.full (h : Contractions T L d ω x) (b : I → I → R) (l : List I) :
    ω (packet T b l x) = ω x * pairs (fun i j => d i j + b i j) l := by
  induction l using (measure (@List.length I)).wf.induction with
  | h l ih =>
    cases l with
    | nil => rw [packet_empty, pairs_empty, mul_one]
    | cons i l =>
      rw [h.step, pairs_cons, ← smul_eq_mul, ← mark_smul]
      exact mark_local _ _ fun k hk => ih k (show k.length < (i :: l).length by simp; omega)

theorem Contractions.trim (h : Contractions T L d ω x) (b a : I → I → R) (l : List I) :
    ω (packet T (fun i j => b i j - a i j) l x) =
      ω x * pairs (fun i j => d i j + b i j - a i j) l := by
  rw [h.full]
  simp only [add_sub_assoc]

#print axioms XuGap.Measured.Window.Contractions
#print axioms XuGap.Measured.Window.Contractions.step
#print axioms XuGap.Measured.Window.Contractions.full
#print axioms XuGap.Measured.Window.Contractions.trim

end XuGap.Measured.Window
