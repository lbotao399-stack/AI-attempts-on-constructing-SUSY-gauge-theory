import XuGap.CommonWords

/-! # Insert one variable anywhere in a noncommutative ordered product -/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 Function
namespace XuGap.CommonOS

variable {k n : ℕ} [NeZero n] (β m : ℝ)
    (X : Fin k → Config n → Obs n) (i : Fin k)

def productRead (U : Config n) := (List.ofFn fun j => X j U).prod

omit [NeZero n] in
theorem product_expansion (h : ∀ j, Expansion (X j)) : Expansion (productRead X) :=
  Expansion.prod X h

omit [NeZero n] in
theorem insert_expansion (h : ∀ j, Expansion (X j))
    {f : Config n → Obs n} (hf : Expansion f) : Expansion (productRead (update X i f)) := by
  apply product_expansion
  intro j
  by_cases he : j = i
  · subst j
    rwa [update_self]
  · rw [update_of_ne he]
    exact h _

omit [NeZero n] in
theorem at_link (f : Config n → Obs n) (U : Config n) :
    productRead (update X i f) U = MultilinearMap.mkPiAlgebraFin ℂ k (Obs n)
      (update (fun j => X j U) i (f U)) := by
  have h : (fun j => update X i f j U) = update (fun j => X j U) i (f U) := by
    funext j
    by_cases he : j = i
    · subst j
      rw [update_self,update_self]
    · rw [update_of_ne he,update_of_ne he]
  unfold productRead
  rw [h]
  rfl

def insertRead (f : Config n → Obs n) :=
  expect β m (productRead (update X i f))

theorem insert_add (h : ∀ j, Expansion (X j))
    {f g : Config n → Obs n} (hf : Expansion f) (hg : Expansion g) :
    insertRead β m X i (fun U => f U + g U) =
      insertRead β m X i f + insertRead β m X i g := by
  unfold insertRead
  rw [← read_add β m (insert_expansion X i h hf) (insert_expansion X i h hg)]
  apply congrArg (expect β m)
  funext U
  simp only [at_link,MultilinearMap.map_update_add]

theorem insert_sub (h : ∀ j, Expansion (X j))
    {f g : Config n → Obs n} (hf : Expansion f) (hg : Expansion g) :
    insertRead β m X i (fun U => f U - g U) =
      insertRead β m X i f - insertRead β m X i g := by
  unfold insertRead
  rw [← read_sub β m (insert_expansion X i h hf) (insert_expansion X i h hg)]
  apply congrArg (expect β m)
  funext U
  simp only [at_link,MultilinearMap.map_update_sub]

theorem insert_scale (f : Config n → Obs n) (c : ℂ) :
    insertRead β m X i (fun U => c • f U) = c • insertRead β m X i f := by
  unfold insertRead
  rw [← read_scale]
  apply congrArg (expect β m)
  funext U
  simp only [at_link,MultilinearMap.map_update_smul]

#print axioms XuGap.CommonOS.productRead
#print axioms XuGap.CommonOS.product_expansion
#print axioms XuGap.CommonOS.insert_expansion
#print axioms XuGap.CommonOS.at_link
#print axioms XuGap.CommonOS.insertRead
#print axioms XuGap.CommonOS.insert_add
#print axioms XuGap.CommonOS.insert_sub
#print axioms XuGap.CommonOS.insert_scale

end XuGap.CommonOS
