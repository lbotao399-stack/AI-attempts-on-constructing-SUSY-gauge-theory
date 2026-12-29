import XuGap.OriginalCanonicalRGSource851

/-! Literal variable-length ordered contact path on changing finite row spaces.
Only flatten uninterrupted contact segments; a newly born fine-only marker is not
moved backward through an invented inverse. Actual paths and covectors remain
draw-dependent until the complete source coefficient is read. -/
noncomputable section
namespace XuGap.OriginalCanonicalRGSource851

variable {I J K : Type}

theorem contactWord_append (xs ys : List (ContactPair I)) (a : Bra I) :
    contactWord (xs ++ ys) a = contactWord xs (contactWord ys a) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, contactWord, ih]

/-- A finite chronological contact/substitution segment. The endpoint type
may change at each step, so the original rectangular row dimensions survive.
At a step the supplied contacts act on the input row space J, followed in
source order by pullback of the next endpoint K into J. -/
inductive ContactPath (I : Type) : Type → Type 1
  | nil : ContactPath I I
  | step {J K : Type} :
      ContactPath I J → (Test K →ₗ[ℂ] Test J) → List (ContactPair J) → ContactPath I K

def ContactPath.eval : {J : Type} → ContactPath I J → Bra J → Bra I
  | _, .nil, a => a
  | _, .step C P ps, a => C.eval (contactWord ps (ExteriorAlgebra.map P a))

def ContactPath.rows : {J : Type} → ContactPath I J → (Test J →ₗ[ℂ] Test I)
  | _, .nil => LinearMap.id
  | _, .step C P _ => C.rows.comp P

def ContactPath.contacts : {J : Type} → ContactPath I J → List (ContactPair J)
  | _, .nil => []
  | _, .step C P ps => (C.contacts ++ ps).map fun p => p.pull P

theorem ContactPath.eval_flat (C : ContactPath I J) (a : Bra J) :
    C.eval a = ExteriorAlgebra.map C.rows (contactWord C.contacts a) := by
  induction C with
  | nil => simp [ContactPath.eval,ContactPath.rows,ContactPath.contacts,contactWord]
  | @step J K C P ps ih =>
    simp only [ContactPath.eval,ContactPath.rows,ContactPath.contacts]
    rw [ih,←contactWord_append,contactWord_natural]
    change ExteriorAlgebra.map C.rows
      (ExteriorAlgebra.map P (contactWord ((C.contacts ++ ps).map fun p => p.pull P) a)) =
      ExteriorAlgebra.map (C.rows.comp P)
        (contactWord ((C.contacts ++ ps).map fun p => p.pull P) a)
    rw [←ExteriorAlgebra.map_comp_map P C.rows]
    rfl

theorem ContactPath.eval_empty (C : ContactPath I J) : C.eval 1 = 1 := by
  rw [ContactPath.eval_flat,contactWord_empty,map_one]

theorem ContactPath.read_weighted (C : ContactPath I J) (F : Ket I) (w : ℂ)
    (a : Bra J) :
    (w • F) (C.eval a) =
      canonical C.rows (w • F) (contactWord C.contacts a) := by
  rw [ContactPath.eval_flat]
  rfl

/-- For a draw-dependent path and bare ket, equality is pointwise in the
actual history. This deliberately keeps the endpoint field, source weight,
row pull and contact sequence within the same history argument. -/
theorem ContactPath.history_read {H : Type*} (C : H → ContactPath I J)
    (F : H → Ket I) (w : H → ℂ) (a : H → Bra J) :
    (fun h => (w h • F h) ((C h).eval (a h))) =
      (fun h => canonical (C h).rows (w h • F h) (contactWord (C h).contacts (a h))) := by
  funext h
  exact ContactPath.read_weighted (C h) (F h) (w h) (a h)

end XuGap.OriginalCanonicalRGSource851
end
#print axioms XuGap.OriginalCanonicalRGSource851.contactWord_append
#print axioms XuGap.OriginalCanonicalRGSource851.ContactPath.eval_flat
#print axioms XuGap.OriginalCanonicalRGSource851.ContactPath.eval_empty
#print axioms XuGap.OriginalCanonicalRGSource851.ContactPath.read_weighted
#print axioms XuGap.OriginalCanonicalRGSource851.ContactPath.history_read
