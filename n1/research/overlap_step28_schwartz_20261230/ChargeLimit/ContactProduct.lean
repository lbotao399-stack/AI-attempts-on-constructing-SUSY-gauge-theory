import ChargeLimit.ContactGroup

/-! An associative product gives all cross contractions. Individual
factors on either side may already have internal contacts. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite


def join (t : ℂ) (X Y : Grassmann N) : Grassmann N :=
  wick N t (wick N (-t) X * wick N (-t) Y)

variable (t : ℂ) (X Y Z : Grassmann N)

theorem join_unit : join t X 1 = X := by rw [join,wick_unit,mul_one,wick_right]

theorem unit_join : join t 1 X = X := by rw [join,wick_unit,one_mul,wick_right]

theorem join_wick : join t (wick N t X) (wick N t Y) = wick N t (X * Y) := by
  rw [join,wick_left,wick_left]

theorem join_assoc : join t (join t X Y) Z = join t X (join t Y Z) := by
  simp only [join,wick_left,mul_assoc]

theorem join_letter (p : Component N) :
    join t X (gluino p) = X * gluino p + ∑ r, (t * C N p r) • Paper.deriv r X := by
  simp only [join,wick_gen,wick_insert,wick_right,wick_deriv]

theorem join_pair (p q : Component N) :
    join t (gluino p) (gluino q) = gluino p * gluino q + (t * C N q p) • 1 := by
  rw [join,wick_gen,wick_gen,wick_pair]

/-- The corresponding multi-letter product in the physical algebra. -/
def complete (M : MatrixZ) (U : GaugeField (N*2)) (w : Sites N) :=
  average N (rawWord M U w)

theorem complete_single (M : MatrixZ) (U : GaugeField (N*2)) (i : Lattice N × Paper.Field) :
    complete M U [i] = Finite.mixed M i.1 U i.2 := by
  rw [complete,average_disjoint _ _ _ (by simp)]
  simp [literal]

theorem complete_append (M : MatrixZ) (U : GaugeField (N*2)) (w v : Sites N) :
    complete M U (w ++ v) = join 1 (complete M U w) (complete M U v) := by
  simp only [complete,← wick_one,join_wick,rawWord,List.map_append,List.prod_append]

theorem complete_snoc (M : MatrixZ) (U : GaugeField (N*2)) (w : Sites N)
    (i : Lattice N × Paper.Field) :
    complete M U (w ++ [i]) = join 1 (complete M U w) (Finite.mixed M i.1 U i.2) := by
  rw [complete_append,complete_single]

theorem complete_empty (M : MatrixZ) (U : GaugeField (N*2)) :
    complete M U [] = 1 := by simp [complete,rawWord,average_one]

theorem complete_fold (M : MatrixZ) (U : GaugeField (N*2)) (w : Sites N) :
    complete M U w = w.foldl (fun X i => join 1 X (Finite.mixed M i.1 U i.2)) 1 := by
  induction w using List.reverseRecOn with
  | nil => exact complete_empty M U
  | append_singleton w i ih => rw [complete_snoc,ih,List.foldl_append]; rfl

end ChargeLimit.Contact
