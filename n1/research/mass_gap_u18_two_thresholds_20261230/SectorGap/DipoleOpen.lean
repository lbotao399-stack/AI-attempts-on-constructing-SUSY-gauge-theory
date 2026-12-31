import SectorGap.DipoleGram

/-!
# Continue from a reflected pair at distance two

An exact zero at one fixed separation makes an entire row vanish
on a half space. Time translation and uniqueness in the tube then
give the row at every ordered pair.
-/

noncomputable section
open scoped Topology InnerProductSpace
open Filter Function GoT LatticeGap LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Split
namespace SectorGap.Dipole
open Point

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

def early (G : Points) (V : Label) : Prop :=
  ∀ W (x : Fin 2 → E4), x 0 0 < x 1 0 → G 2 x ![V,W] = 0

def reading (G : Points) (o : Ops) (V : Label) : ℂ :=
  G 2 (axis (-1) 1) ![V,o.star V]

theorem coord (a : Fin 2) (μ : Fin 4) : Continuous fun x : Fin 2 → E4 => x a μ :=
  (EuclideanSpace.proj μ : E4 →L[ℝ] ℝ).continuous.comp (continuous_apply a)

theorem extend (B : Built S G o M) {V : Label} {O : Set (Fin 2 → E4)}
    (op : IsOpen O) (ne : O.Nonempty)
    (inc : ∀ x ∈ O, x 0 0 < x 1 0)
    (zero : ∀ W x, x ∈ O → G 2 x ![V,W] = 0) : early G V := by
  obtain ⟨x₀,h₀⟩ := ne
  intro W x hx
  rw [← B.value _ _ _ (two_order hx)]
  refine zero_of_open (B.continues 2 ![V,W]).1 op h₀ (two_order (inc x₀ h₀)) ?_ (two_order hx)
  intro y hy
  rw [B.value _ _ _ (two_order (inc y hy)),zero W y hy]

theorem row (B : Built S G o M) (r : ReflectionClauses S G o)
    {V : Label} (h : reading G o V = 0) :
    ∀ W y, 0 < y 0 → G 2 ![timePoint (-1),y] ![V,W] = 0 := by
  obtain ⟨A,a⟩ := vectors B r
  have z : A (o.star V) (timePoint 1) = 0 :=
    inner_self_eq_zero.mp ((a V (o.star V) (timePoint 1) (by simp [timePoint])).trans h)
  intro W y hy
  rw [← a _ _ _ hy,z,inner_zero_left]

theorem early_of_zero (B : Built S G o M) (r : ReflectionClauses S G o) (tr : TranslationClause G)
    {V : Label} (h : reading G o V = 0) : early G V := by
  let O : Set (Fin 2 → E4) := {x | x 0 0 + 1 < x 1 0}
  have op : IsOpen O := isOpen_lt ((coord 0 0).add continuous_const) (coord 1 0)
  have ne : O.Nonempty := ⟨axis (-1) 1, by norm_num [O,axis,timePoint]⟩
  have inc (x) (hx : x ∈ O) : x 0 0 < x 1 0 := lt_trans (by linarith) hx
  refine extend B op ne inc ?_
  intro W x hx
  let a := timePoint (-1) - x 0
  have ya : 0 < (x 1 + a) 0 := by
    change x 0 0 + 1 < x 1 0 at hx
    simp only [a,PiLp.add_apply,PiLp.sub_apply,timePoint,EuclideanSpace.single_apply,if_true]
    linarith
  have e : (fun j => x j + a) = ![timePoint (-1), x 1 + a] := by
    funext j
    fin_cases j
    · change x 0 + (timePoint (-1) - x 0) = timePoint (-1)
      abel
    rfl
  rw [← tr _ a _ _ (apart_at 0 (inc x hx)),e]
  exact row B r h W _ ya

end SectorGap.Dipole

#print axioms SectorGap.Dipole.coord
#print axioms SectorGap.Dipole.extend
#print axioms SectorGap.Dipole.row
#print axioms SectorGap.Dipole.early_of_zero
