import GroupedPaths.ChartScale

/-! A bounded symbol, its direct lift and the actual curved factor. The product comparison keeps the direct lifted product separate from the ordered product of lifts. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω l m n : Type} {α : ℝ} [Fintype l] [Fintype m] [Fintype n]
    {a b : ℝ}

variable {t δ : ℝ} (ht : SmallChart t δ) (ha : 0 ≤ α)

structure LiftBounds (α t δ : ℝ) (F F₀ : Ω → Matrix m n ℂ) : Prop where
  lift : Admits α F₀ (t^2)
  error : Admits α (fun x => F x - F₀ x) (δ*t^4)

variable {F F₀ : Ω → Matrix m n ℂ} {G G₀ : Ω → Matrix l m ℂ}
    {B : Ω → Matrix l n ℂ}

include ht ha in
theorem LiftBounds.actual (h : LiftBounds α t δ F F₀) :
    Admits α F (2*t^2) := by
  refine ((h.error.add h.lift ha).congr (g := F) (fun x => sub_add_cancel _ _)).mono ?_
  linarith only [ht.bound (show 4 ≤ 18 by decide), one_le_pow₀ ht.one (n := 2)]

include ht ha in
theorem LiftBounds.product (g : LiftBounds α t δ G G₀) (f : LiftBounds α t δ F F₀)
    (grouped : Admits α (fun x => G₀ x * F₀ x - B x) (δ*t^6)) :
    Admits α (fun x => G x * F x - B x) (4*δ*t^6) := by
  have tp := ht.pos
  have dp := ht.nn
  have left := g.error.mul (f.actual ht ha) ha (by positivity) (by positivity)
  have right := g.lift.mul f.error ha (by positivity) (by positivity)
  have h := (left.add right ha).add grouped ha
  refine (h.mono (show δ*t^4*(2*t^2) + t^2*(δ*t^4) + δ*t^6 ≤ 4*δ*t^6 from
    le_of_eq (by ring))).congr (fun x => ?_)
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  abel

include ht ha in
theorem LiftBounds.on_range {D : Ω → Matrix n l ℂ} {W : Ω → Matrix m l ℂ}
    (f : LiftBounds α t δ F F₀) (d : Admits α D (t^5))
    (grouped : Admits α (fun x => F₀ x * D x - W x) (δ*t^11)) :
    Admits α (fun x => F x * D x - W x) (2*δ*t^11) := by
  have tp := ht.pos
  have dp := ht.nn
  have h := (f.error.mul d ha (by positivity) (by positivity)).add grouped ha
  refine (h.mono (show δ*t^4*t^5 + δ*t^11 ≤ 2*δ*t^11 by
    linarith only [ht.mono (show 9 ≤ 11 by decide)])).congr (fun x => ?_)
  simp only [Matrix.sub_mul]
  abel

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.LiftBounds
#print axioms XuGap.GroupedPaths.LiftBounds.actual
#print axioms XuGap.GroupedPaths.LiftBounds.product
#print axioms XuGap.GroupedPaths.LiftBounds.on_range
