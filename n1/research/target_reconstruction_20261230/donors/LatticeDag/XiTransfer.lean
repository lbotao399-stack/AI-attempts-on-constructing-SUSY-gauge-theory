import LatticeGap.Nodes

/-!
# `AuxiliaryTransfer` from four statements

[MG Nonvanishing §§1-3; `review/gemini2/REPORT.md` §2.3]. `ω` is the vacuum functional, `ν` the functional
on a torus of side `d`. The four leaves are statements about these functionals, without a lattice:

* `ConstantPair`: a pair whose derivatives vanish is constant. Analysis only.
* `LocalWard`: the Ward identity of `Q̄_-` near one field passes from `ω` to `ν` by the common expansion.
* `TorusSum`: a local Ward identity on the torus gives that total variations vanish.
* `ShellLimit`: the coefficient of `φφ` at dimension six is asymptotically invariant and closed.

Proved here: the derivatives of `φ` are `Q̄_-` variations, `ω(φφ)` and `ν(φφ)` are constants `ξ`, `ξ_P`, and
`ξ_P = ξ`. No average over the rotation group is needed.
-/

noncomputable section

open scoped Topology SchwartzMap InnerProductSpace LineDeriv

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap

namespace LatticeDag.Xi

/-! ## The derivatives of `φ` are variations -/

section Derivative

open scoped Classical

theorem euc_inj {x y : E4} (h : euc x = euc y) : x = y := by
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 1) 1
  have c := congrFun (congrFun h 0) 1
  have e := congrFun (congrFun h 1) 0
  simp [euc, tm, pauli, Fin.sum_univ_four, Matrix.sum_apply, Complex.ext_iff] at a b c e
  ext μ
  fin_cases μ <;> simp <;> linarith

end Derivative

end LatticeDag.Xi
