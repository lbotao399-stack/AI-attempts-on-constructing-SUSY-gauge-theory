import GoT.Proof.CalculusLaws
import GoT.Stmt.EnergyDense
import WardDag.GapBack

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

theorem WardProof.GapBack (ed : Stmt.EnergyDense) : Ward.GapBack := by
  intro T s K e e0 hl hμ
  let c : T.U.BorelCalculus := ⟨K.read, K.μ, K.finite, K.support, K.one, K.add, K.smul, K.mul, K.star,
    K.bound, K.measure, K.square, K.trans⟩
  refine ⟨e, e0, fun f hf v => ?_, fun v hv => ?_⟩
  · have a : Band.smear T.U f v = 0 := by
      rw [CalculusLaws.smear_read c, CalculusLaws.read_eq_zero c (CalculusLaws.symbol_bdd f), ae_iff]
      refine measure_mono_null (t := (gapped e)ᶜ) (fun p hp hg => ?_) (hμ v)
      exact Set.disjoint_left.mp hf (subset_tsupport _ hp) hg
    exact a
  · refine (ed T.H T.U s.spectrum).2.2.1 e e0.le v fun w hw => ?_
    rw [hl, Submodule.mem_span_singleton] at hw
    obtain ⟨z, rfl⟩ := hw
    rw [inner_smul_left, hv, mul_zero]

end GoT
