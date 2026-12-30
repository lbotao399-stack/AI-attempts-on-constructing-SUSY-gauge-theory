import GoT.Compat
import GoT.Lib.Terms
import GoT.Stmt.StressPairs
import GoT.Sanity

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

set_option maxHeartbeats 4000000 in
theorem pair_right (h : Core T) (α β α' β' : Fin 2) :
    T.δ α (T.δb α' (T.bi T.R β β')) + T.δ α (T.δb β' (T.bi T.R β α')) =
      -(T.a : ℂ) • (T.biΘ β β' α α' + T.biΘ β α' α β') +
      (3 * T.a / 4 : ℂ) • (T.dd α α' (T.bi T.R β β') + T.dd α β' (T.bi T.R β α')) -
      (T.a / 4 : ℂ) • (T.dd β β' (T.bi T.R α α') + T.dd β α' (T.bi T.R α β')) := by
  have e : epsd α' β' = - epsd β' α' := by
    fin_cases α' <;> fin_cases β' <;> simp [epsd, eps]
  rw [h.δbR, h.δbR, e]
  simp only [map_add, map_neg, map_smul, Theory.bi, map_sum, h.δJb]
  simp only [Theory.biΘ, Theory.dd, Theory.C1, Theory.C3, Theory.divR, Fin.sum_univ_four, lc_eq,
    lcZ_tab, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  clear e
  generalize (T.a : ℂ) = a
  fin_cases α <;> fin_cases β <;> fin_cases α' <;> fin_cases β' <;>
    simp [tab, tm, pauli] <;> match_scalars <;> (try ring_nf) <;> (try simp only [I_sq]) <;> (try ring_nf)

set_option maxHeartbeats 4000000 in
theorem pair_left (h : Core T) (α β α' β' : Fin 2) :
    T.δb α' (T.δ α (T.bi T.R β β')) + T.δb α' (T.δ β (T.bi T.R α β')) =
      (T.a : ℂ) • (T.biΘ β β' α α' + T.biΘ α β' β α') +
      (3 * T.a / 4 : ℂ) • (T.dd α α' (T.bi T.R β β') + T.dd β α' (T.bi T.R α β')) -
      (T.a / 4 : ℂ) • (T.dd β β' (T.bi T.R α α') + T.dd α β' (T.bi T.R β α')) := by
  have e : eps α β = - eps β α := by
    fin_cases α <;> fin_cases β <;> simp [eps]
  rw [h.δR, h.δR, e]
  simp only [map_add, map_sub, map_neg, map_smul, Theory.bi, map_sum, h.δbJ]
  simp only [Theory.biΘ, Theory.dd, Theory.C1, Theory.C3, Theory.divR, Fin.sum_univ_four, lc_eq,
    lcZ_tab, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  clear e
  generalize (T.a : ℂ) = a
  fin_cases α <;> fin_cases β <;> fin_cases α' <;> fin_cases β' <;>
    simp [tab, tm, pauli] <;> match_scalars <;> (try ring_nf) <;> (try simp only [I_sq]) <;> (try ring_nf)


end StressPairs

theorem Proof.StressPairs : Stmt.StressPairs := fun _ h α α' β β' =>
  ⟨StressPairs.pair_right h α β α' β', StressPairs.pair_left h α β α' β'⟩

end GoT
