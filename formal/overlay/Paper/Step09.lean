import Paper.Step08

/-! # Step 9: large fields -/
noncomputable section
set_option maxRecDepth 3000
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.CF.Tulip YM.Tree Filter Finset
open scoped Topology Matrix.Norms.L2Operator

/-- **Step 9.** Take parameters at scale `j+1` as in Step 8. For every gauge field the density at scale `j` has the form of Step 8, with one more factor and with the
interaction restricted to the regions where all plaquettes are small. The factor is a sum over the families of disjoint regions that together contain all large plaquettes. The activities of these
regions decay exponentially with the size of the region, and their sum is bounded by a thousandth of `smallness j`, the same bound as for the interaction. -/
theorem step09 (P : Setting) (m : ℕ+) (k : ℕ) (H : Ladder P m k) (j : ℕ) (hj : j<k) (c : Couplings (H.side (j+1))) (hc : 53/100*P.expected (j+1) ≤ c.beta ∧ c.beta ≤ 7/4*P.expected (j+1)) (s : H.IsSmall (j+1) (3*P.smallness j) c) :
    (∀ V τ, H.density j (H.next j c) (V,τ) =
      Complex.exp ((H.next j c).constant-H.gaugeAction j (H.next j c).beta V-H.determinant j (H.loom j (V,τ))) •
        H.apply j (H.loom j (V,τ)) ((NormedSpace.exp (H.interactionAt j (H.next j c) V) : Cipher (H.side j))*H.largeFactor j (H.next j c) V τ)
          (H.gluinoVector j (H.loom j (V,τ)))) ∧
    H.LocalLargeFields j (P.smallness j/1000) (H.next j c).large :=
  ⟨fun V τ => H.density_eq j _ V τ,H.large_terms (((step10 P m k H j hj).1 c hc s).2.1.toCost)⟩
end Paper
