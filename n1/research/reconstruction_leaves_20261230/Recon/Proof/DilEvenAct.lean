import Recon.Stmt.DilationNodes

/-!
# `EvenAct`: the variation of an even field is even

The rotation by `2π` fixes the points and acts on the labels by the parity, so a word keeps its value when every label is replaced by its
parity image. In `Dilates` the fields `Θ` and `u` are even, so the two-point functions of the variation `W` with `v` and with `par v` are the same.
-/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi

namespace Recon.Flow.EvenW

variable {T : Theory} {K : Ker T.L} {ω : Word T.L → ℂ}

theorem neg_one_unitary : (-1 : SL2).1 ∈ unitary M2 := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, unitary.mem_iff]; simp

/-- The rotation by `2π` fixes the points. -/
theorem fixed {x x' : E4} (h : euc x' = (-1 : SL2).1 * euc x * (-1 : SL2).1ᵀ) : x' = x := Xi.euc_inj (by rw [h]; simp)

/-- A word keeps its value under the parity of all labels. -/
theorem par_word (cl : Clauses T K) (r : Rep K ω) (l : Word T.L) (s : SepA (tests l)) : ω (l.map fun p => (T.par p.1, p.2)) = ω l := by
  refine Xi.rotate cl r (-1) (-1) neg_one_unitary neg_one_unitary _ _ ?_ s
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun p _ => ⟨rfl, fun x x' e => by rw [fixed e]⟩

/-- `W` does not distinguish `v` from `par v`. -/
theorem same (cl : Clauses T K) (r : Rep K ω) (Θe : ∀ μ ν, T.par (T.Θ μ ν) = T.Θ μ ν) {u W : T.L} (ue : T.par u = u)
    (d : Decay.Dilates T ω u W) (v : T.L) {g h : Test} (s : SepA [g, h]) : ω [(W, g), (T.par v, h)] = ω [(W, g), (v, h)] := by
  obtain ⟨F, c, a⟩ := WardLabels.cut_away s
  have a : Disjoint (tsupport F) (tsupport h) := a h (List.mem_singleton_self h)
  have one := d v g h F s c a
  have two := d (T.par v) g h F s c a
  have L (μ ν) : ω [(T.Θ μ ν, Decay.xT ν (partialT μ F)), (u, g), (T.par v, h)] = ω [(T.Θ μ ν, Decay.xT ν (partialT μ F)), (u, g), (v, h)] := by
    have z : SepA [Decay.xT ν (partialT μ F), g, h] := by
      refine WardLabels.sepA_cons.2 ⟨(c.compact μ).of_isClosed_subset (isClosed_tsupport _) (Decay.xT_support ν _), ?_, s⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(c.shell μ).mono_left (Decay.xT_support ν _), a.mono_left ((Decay.xT_support ν _).trans (partial_support μ F))⟩
    have := par_word cl r [(T.Θ μ ν, Decay.xT ν (partialT μ F)), (u, g), (v, h)] z
    simpa only [List.map_cons, List.map_nil, Θe, ue] using this
  have S (ν) : ω [(u, partialT ν (Decay.xT ν g)), (T.par v, h)] = ω [(u, partialT ν (Decay.xT ν g)), (v, h)] := by
    have z : SepA [partialT ν (Decay.xT ν g), h] := Decay.sep_sub ((partial_support ν _).trans (Decay.xT_support ν g)) s
    have := par_word cl r [(u, partialT ν (Decay.xT ν g)), (v, h)] z
    simpa only [List.map_cons, List.map_nil, ue] using this
  simp only [L, S] at two
  exact add_left_cancel (two.symm.trans one)

end Recon.Flow.EvenW

namespace Recon.Flow

/-- **D8.** The variation of an even field is even. -/
theorem evenAct : EvenAct := by
  intro T K ω cl r sep Θe u W ue d
  suffices (-1 : ℂ) • W + T.par W = 0 by rwa [neg_one_smul, neg_add_eq_zero, eq_comm] at this
  refine sep _ fun v g h s => ?_
  have e := (Xi.rules cl r).label [] [(v, h)] W (T.par W) (-1) g s
  have p := EvenW.par_word cl r [(W, g), (T.par v, h)] s
  simp only [List.map_cons, List.map_nil, Xi.par_par] at p
  simp only [List.nil_append] at e
  rw [e, p, EvenW.same cl r Θe ue d v s]; ring

example : EvenAct := evenAct

end Recon.Flow
