import SectorGap.SecondCost

/-!
# The maximal common domain of all sixteen ordered products

These are compositions of the self-adjoint closures. The same
cutoffs converge in every graph, including the second entries.
-/

noncomputable section
open Filter XuGap
open scoped InnerProductSpace LinearPMap Topology

namespace SectorGap.Charges
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : JointSpectrum H} {L ι : Type} [Group L] [TopologicalSpace L]
  (X : ContinuumSector S L ι)

abbrev FourValues (E : Type) := Fin 2 → Bool → E

/-- First i,b then j,c, without interchanging the two factors. -/
structure Twice (x : H) (y : FourValues H) (z : FourValues (FourValues H)) : Prop where
  first : Graph X x y
  next : ∀ i b, Graph X (y i b) (z i b)

def squares (z : FourValues (FourValues H)) := total fun i b => normSum (z i b)

variable {x : H} {y : FourValues H} {z : FourValues (FourValues H)}

theorem repeated (a : x ∈ (translationOp X 0)†.domain) (g : Graph X x y) :
    ∃ z, Twice X x y z := by
  obtain ⟨B,h⟩ := (criterion X 0 x).mp a
  have each (i b) : ∃ t, Graph X (y i b) t := by
    refine (domain X _).mpr ⟨8 * B^2,fun n => ?_⟩
    have cap := part_le (fun i b => 8 * cutEnergy X n (y i b))
      (fun i b => mul_nonneg (by norm_num) (X.fields.susy.positive _)) i b
    rw [second_at_cut X g] at cap
    have bound := pow_le_pow_left₀ (norm_nonneg _) (h n) 2
    linarith
  choose z hz using each
  exact ⟨z,g,hz⟩

theorem product_bound (a : Twice X x y z) (n : ℕ) :
    64 * ‖X.fields.susy.P 0 (cutVector X n x)‖^2 ≤ squares z := by
  rw [← second_at_cut X a.first]
  exact Finset.sum_le_sum fun i _ => add_le_add
    (bounded X (a.next i false) n) (bounded X (a.next i true) n)

theorem time_of_twice (a : Twice X x y z) : x ∈ (translationOp X 0)†.domain := by
  apply (criterion X 0 _).mpr
  exact ⟨Real.sqrt (squares z / 64),fun n =>
    Real.le_sqrt_of_sq_le (by linarith only [product_bound X a n])⟩

theorem product_domain (x : H) :
    (∃ y z, Twice X x y z) ↔ x ∈ (translationOp X 0)†.domain := by
  constructor
  · rintro ⟨y,z,h⟩
    exact time_of_twice X h
  · intro a
    obtain ⟨y,g⟩ := first_of_time X a
    exact ⟨y,repeated X a g⟩

theorem product_cost (a : Twice X x y z) :
    squares z = 64 * ‖(translationOp X 0)† ⟨x,time_of_twice X a⟩‖^2 := by
  have t : Tendsto (fun n => total (fun i b => 8 * cutEnergy X n (y i b)))
      atTop (𝓝 (squares z)) :=
    tendsto_finset_sum Finset.univ fun i _ =>
      ((limit X (a.next i false)).2.2).add ((limit X (a.next i true)).2.2)
  apply tendsto_nhds_unique t
  refine (((lower_limit X (time_of_twice X a) 0).norm.pow 2).const_mul 64).congr'
    (Eventually.of_forall fun n => ?_)
  exact (second_at_cut X a.first n).symm

theorem product_cut (a : Twice X x y z) (i : Fin 2) (b : Bool) (j : Fin 2) (c : Bool)
    (n : ℕ) :
    (axis X.fields.susy j (phase c) (axis X.fields.susy i (phase b) (cutVector X n x)) : H) =
      S.cut n (z i b j c) := by
  have eq : axis X.fields.susy i (phase b) (cutVector X n x) = cutVector X n (y i b) :=
    Subtype.ext (restrict X a.first n i b)
  rw [eq]
  exact restrict X (a.next i b) n j c

theorem product_limit (a : Twice X x y z) (i : Fin 2) (b : Bool) (j : Fin 2) (c : Bool) :
    Tendsto (fun n =>
      (axis X.fields.susy j (phase c) (axis X.fields.susy i (phase b) (cutVector X n x)) : H))
      atTop (𝓝 (z i b j c)) :=
  (S.cut_tendsto _).congr' (Eventually.of_forall fun n => (product_cut X a i b j c n).symm)

end SectorGap.Charges

#print axioms SectorGap.Charges.repeated
#print axioms SectorGap.Charges.product_bound
#print axioms SectorGap.Charges.time_of_twice
#print axioms SectorGap.Charges.product_domain
#print axioms SectorGap.Charges.product_cost
#print axioms SectorGap.Charges.product_cut
#print axioms SectorGap.Charges.product_limit
