import GoT.Defs

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

namespace GoT

namespace StressPairs

variable {T : Theory}

def lcZ (i j k l : Fin 4) : ℤ :=
  -(Matrix.det (Matrix.of fun a b : Fin 4 => if ![i, j, k, l] a = b then (1 : ℤ) else 0))

theorem lc_eq (i j k l : Fin 4) : lc i j k l = (lcZ i j k l : ℂ) := by
  unfold lc lcZ
  rw [Int.cast_neg, Int.cast_det]
  congr 2
  ext a b
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

def tab (i j k l : Fin 4) : ℤ :=
  if i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l then 0 else
  (if i < j then 1 else -1) * (if i < k then 1 else -1) * (if i < l then 1 else -1) *
  (if j < k then 1 else -1) * (if j < l then 1 else -1) * (if k < l then -1 else 1)

theorem lcZ_tab : ∀ i j k l, lcZ i j k l = tab i j k l := by
  decide +kernel

end StressPairs

end GoT
