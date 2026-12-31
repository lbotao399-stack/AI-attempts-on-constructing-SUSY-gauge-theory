import TargetChargedProduct.Measured

/-! Two receivers with no assumption of an invertible limiting normalization or logarithmic slope. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {j : (Field → ℂ) →ₗ[ℂ] V}

variable {S : Schedule} (Y : Selection S) {T : Sequence} {o' : Ops Label}
    {b : ℂ} {c : ℝ} {Z : Rotation}

theorem point_result (E : Away G) (hb : b ≠ 0) (hc : c ≠ 0) (d : Profiles o G j Y c)
    (h : FourTests o G j Y.scales Z b c) : ShortDistance o G j :=
  point_short E ⟨Y.scales,Y.run,Z,b,c,hb,hc,profiles Y d,h⟩

theorem tests (hb : b ≠ 0) (hc : c ≠ 0)
    (d : ∃ᶠ p in atTop, Readings T o' Y p (average2 (freePlane c) p))
    (h : ∃ᶠ p in atTop, FiniteFour T o' Y.scales Z b c p) :
    Nonempty (LatticeTests T o') :=
  ⟨Y.scales,Y.run,Z,b,c,hb,hc,d.mono (fun _ e => readings Y e),h⟩

theorem lattice_result (L : T.converges G j) (E : Away G) (H : TargetLabels o o' j)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (d : ∃ᶠ p in atTop, Readings T o' Y p (average2 (freePlane c) p))
    (h : ∃ᶠ p in atTop, FiniteFour T o' Y.scales Z b c p) :
    ShortDistance o G j := by
  obtain ⟨x⟩ := tests Y hb hc d h
  exact lattice_short L E H x

#print axioms TargetReconstruction.ShortTest.Charged.point_result
#print axioms TargetReconstruction.ShortTest.Charged.lattice_result

end
end TargetReconstruction.ShortTest.Charged
