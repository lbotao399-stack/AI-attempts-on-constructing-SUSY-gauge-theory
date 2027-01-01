import ChargeLimit.WhitneyBilinear

/-! The induced quadratic action inherits translations by one coarse
site from translations by two fine sites. Polarization preserves this symmetry. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

def slide (A : Edges N) (z : Sites N) : Edges N := fun i => translate (A i) z

lemma slide_cancel (A : Edges N) (z : Sites N) : slide (slide A (-z)) z = A := by
  funext i x
  simp [slide,translate]

lemma slide_sub (A B : Edges N) (z : Sites N) :
    slide (A-B) z = slide A z - slide B z := rfl

lemma slide_curl (A : Edges N) (z : Sites N) (i j : Fin 4) :
    curl (slide A z) i j = translate (curl A i j) z := by
  funext x
  simp only [delta,slide,translate,add_right_comm x _ z]

lemma slide_energy (A : Edges N) (z : Sites N) : energy (slide A z) = energy A := by
  simp only [energy,action,slide_curl]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => translated _ _

lemma slide_down (a : Edges (N*2)) (z : Sites N) (w : Sites (N*2))
    (h : ∀ x, fineSite (x+z) = fineSite x + w) :
    down (slide a w) = slide (down a) z := by
  funext i x
  simp only [down_formula,slide,translate,h,add_right_comm _ _ w]

lemma shift_le (A : Edges N) (z : Sites N) (w : Sites (N*2))
    (h : ∀ x, fineSite (x+z) = fineSite x + w) :
    schur (slide A z) ≤ schur A := by
  obtain ⟨a,ha,he⟩ := attained A
  have hh := slide_down a z w h
  rw [ha] at hh
  exact (minimal hh).trans_eq ((slide_energy _ _).trans ((equality ha).mpr he))

theorem shift_schur (A : Edges N) (i : Fin 4) : schur (slide A (unitStep i)) = schur A := by
  let z : Sites N := unitStep i
  let w : Sites (N*2) := unitStep i + unitStep i
  have h (x : Sites N) : fineSite (x+z) = fineSite x + w := by
    simp only [z,w,site_twice,add_assoc]
  have hn (x : Sites N) : fineSite (x+ -z) = fineSite x + -w := by
    have he := h (x+ -z)
    rw [neg_add_cancel_right] at he
    rw [← sub_eq_add_neg (fineSite x) w]
    exact eq_sub_iff_add_eq.mpr he.symm
  refine le_antisymm (shift_le A z w h) ?_
  have he := shift_le (slide A z) (-z) (-w) hn
  rwa [show slide (slide A z) (-z) = A by simpa using slide_cancel A (-z)] at he

end ChargeLimit.Whitney
