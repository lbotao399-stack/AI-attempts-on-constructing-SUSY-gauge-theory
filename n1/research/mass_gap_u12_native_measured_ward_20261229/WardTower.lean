import XuGap.WardOrder

/-!
# Several odd equations acting on the same measurement

The equations may repeat. They have no mutual commutation hypothesis.
Moving them past the *same* measurement exhausts the list of incidences.
-/

noncomputable section
namespace XuGap.Measured

variable {I J R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F]

/-- The sign for moving an odd operator past the external coefficient. -/
def outside (H : E →ₗ[R] E) (u : List I → E) (l : List I) : E :=
  grade (fun k => H (u k)) l

theorem outside_mark (a : I → R) (H : E →ₗ[R] E) (u : List I → E) (l : List I) :
    outside H (fun k => -mark a u k) l = mark a (outside H u) l := by
  rw [outside, show outside H u = grade (fun k => H (u k)) from rfl, mark_grade]
  simp only [map_neg, mark_map, grade_sign]
  split_ifs <;> simp

variable (a : J → I → R) (L : J → E →ₗ[R] E) (M : E → List I → E)

/-- Contacts acting on one measured word, with a minus sign per letter. -/
def tower (a : J → I → R) (u : List I → E) : List J → List I → E
  | [], l => u l
  | j :: p, l => -mark (a j) (tower a u p) l

/-- Graded commutator with the first displayed equation on the outside. -/
def commutators : List J → E → List I → E
  | [], x, l => M x l
  | j :: p, x, l => outside (L j) (commutators p x) l -
      (-1 : R) ^ p.length • commutators p (L j x) l

theorem tower_map (H : E →ₗ[R] F) (u : List I → E) (p : List J) (l : List I) :
    H (tower a u p l) = tower a (fun k => H (u k)) p l := by
  induction p generalizing l with
  | nil => rfl
  | cons j p ih =>
    rw [tower, map_neg, mark_map, tower]
    simp only [ih]

theorem tower_short (u : List I → E) (p : List J) (l : List I)
    (h : l.length < p.length) : tower a u p l = 0 := by
  induction p generalizing l with
  | nil => simp at h
  | cons j p ih =>
    have zero (k : List I) (hk : k.length < l.length) : tower a u p k = 0 :=
      ih k (by simp at h; omega)
    rw [tower, mark_local (a j) l zero, mark_const_zero, neg_zero]

theorem tower_pass
    (h : ∀ j x l, outside (L j) (M x) l = M (L j x) l - mark (a j) (M x) l)
    (p : List J) (i : J) (x : E) (l : List I) :
    outside (L i) (tower a (M x) p) l =
      (-1 : R) ^ p.length • tower a (M (L i x)) p l - mark (a i) (tower a (M x) p) l := by
  induction p generalizing l with
  | nil => simp only [tower, List.length_nil, pow_zero, one_smul, h]
  | cons j p ih =>
    have e (x : E) : tower a (M x) (j :: p) = fun k => -mark (a j) (tower a (M x) p) k := by
      funext k
      rfl
    rw [e, e, outside_mark, funext ih, mark_sub, mark_smul, mark_neg, mark_swap (a j) (a i),
      List.length_cons, pow_succ, mul_neg_one, neg_smul, smul_neg]
    abel

theorem commutators_eq
    (h : ∀ j x l, outside (L j) (M x) l = M (L j x) l - mark (a j) (M x) l)
    (p : List J) (x : E) (l : List I) :
    commutators L M p x l = tower a (M x) p l := by
  induction p generalizing x l with
  | nil => rfl
  | cons j p ih =>
    rw [commutators, funext (ih x), ih, tower_pass a L M h, tower]
    abel

theorem measured_tower (T : I → E →ₗ[R] E) (b : I → I → R)
    (h : ∀ j i x, L j (T i x) = a j i • x - T i (L j x)) (p : List J) (x : E) (l : List I) :
    commutators L (fun y k => measured T b k y) p x l =
      tower a (fun k => measured T b k x) p l := by
  apply commutators_eq
  intro j y k
  rw [outside, grade_pow R]
  exact measured_pass T b (a j) (L j) (h j) k y

#print axioms XuGap.Measured.outside
#print axioms XuGap.Measured.outside_mark
#print axioms XuGap.Measured.tower
#print axioms XuGap.Measured.commutators
#print axioms XuGap.Measured.tower_map
#print axioms XuGap.Measured.tower_short
#print axioms XuGap.Measured.tower_pass
#print axioms XuGap.Measured.commutators_eq
#print axioms XuGap.Measured.measured_tower

end XuGap.Measured
