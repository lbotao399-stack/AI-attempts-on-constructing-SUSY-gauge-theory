import ActualHardTwoHaar

/-! Exact physical MID oriented link path expanded to literal FINE
two-link reads. Keep both endpoints and inverse order, no fermion
doubling and no replacement coarse Wilson law. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Paper Matrix

abbrev MidRead (N : ℕ+) := CoarseLink N × Bool
abbrev FineRead (N : ℕ+) := FineLink N × Bool

def readGauge {N : ℕ+} (U : GaugeField N) (r : (Lattice N × Fin 4) × Bool) : SU2 :=
  if r.2 then U r.1 else (U r.1)⁻¹

def expandHardRead (N : ℕ+) (r : MidRead N) : List (FineRead N) :=
  if r.2 then [(firstLink N r.1,true),(secondLink N r.1,true)]
  else [(secondLink N r.1,false),(firstLink N r.1,false)]

def expandHardPath (N : ℕ+) (p : List (MidRead N)) : List (FineRead N) :=
  p.flatMap (expandHardRead N)

theorem actual_hard_read_exact (N : ℕ+) (U : GaugeField (N*2)) (r : MidRead N) :
    readGauge (fermionLinks U) r =
      ((expandHardRead N r).map (readGauge U)).prod := by
  rcases r with ⟨e,b⟩
  cases b <;> simp [readGauge,expandHardRead,fermionLinks,firstLink,secondLink,mul_inv_rev]

theorem actual_hard_path_exact (N : ℕ+) (U : GaugeField (N*2))
    (p : List (MidRead N)) :
    (p.map (readGauge (fermionLinks U))).prod =
      ((expandHardPath N p).map (readGauge U)).prod := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    simp only [List.map_cons,List.prod_cons,expandHardPath,List.flatMap_cons,
      List.map_append,List.prod_append]
    rw [actual_hard_read_exact,ih]
    rfl

theorem actual_hard_path_read_length (N : ℕ+) (p : List (MidRead N)) :
    (expandHardPath N p).length=2*p.length := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    simp only [expandHardPath,List.flatMap_cons,List.length_append,List.length_cons]
    change (expandHardRead N r).length + (expandHardPath N p).length = _
    rw [ih]
    unfold expandHardRead
    split <;> simp <;> omega

/-- Any coefficient in the true MID adjoint transported path reads
exactly the FINE doubled path on the same held Haar fiber. This does
not manufacture its probability weight or its generated shape. -/
theorem actual_hard_held_path_adjoint (N : ℕ+) (R : RField N) (V : GaugeField N)
    (p : List (MidRead N)) :
    adjoint ((p.map (readGauge V)).prod) =
      adjoint (((expandHardPath N p).map
        (readGauge ((hardTwoEquiv N).symm (R,V)))).prod) := by
  have he := hardTwo_inverse_coarse N R V
  rw [←he]
  exact congrArg adjoint (actual_hard_path_exact N ((hardTwoEquiv N).symm (R,V)) p)

#print axioms actual_hard_path_exact
#print axioms actual_hard_path_read_length
#print axioms actual_hard_held_path_adjoint
end Step17Source.Occupied.HardTwo
