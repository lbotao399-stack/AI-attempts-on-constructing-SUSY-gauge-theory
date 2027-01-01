import ChargeLimit.WhitneyStrip

/-! A zero coarse constraint makes the aligned tile sum vanish. After
a shift it pairs only with coarse differences, at a fixed cost. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

theorem strip_price (f : Scalar N) (a : Edges (N*2)) (z : Sites (N*2)) (i j k : Fin 4) :
    |dot f (flux (curl a) (z+unitStep k) i j) - dot f (flux (curl a) z i j)| ≤
      4 * (rough f * total (curl a)) := by
  rw [← dot_sub,bridge,dot_sub]
  exact (abs_sub _ _).trans ((add_le_add (strip_bound _ _ _ _ _ _ _)
    (strip_bound _ _ _ _ _ _ _)).trans_eq (by ring))

theorem flux_price (f : Scalar N) (h : Z ∈ vertical N) (b : Bit) (i j : Fin 4) :
    |dot f (flux Z (offset b) i j)| ≤ 16 * (rough f * total Z) := by
  obtain ⟨a,ha,rfl⟩ := vertical_iff.mp h
  have he := walk (fun z => dot f (flux (curl a) z i j))
    (mul_nonneg (by norm_num) (mul_nonneg (rough_nonneg f) (total_nonneg _)))
    (fun z k => strip_price f a z i j k) 0 b
  have hz : flux (curl a) 0 i j = 0 := by
    rw [flux_eq,show downAt a 0 = 0 from ha]
    simp [curl,diff,funext_iff]
  rw [zero_add,hz,show dot f 0 = 0 by simp [dot],sub_zero] at he
  exact he.trans_eq (by ring)

end ChargeLimit.Whitney
