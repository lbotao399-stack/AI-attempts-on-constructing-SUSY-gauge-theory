import OsCorrectionClaim

/-!
# Normalization, parity and all adjacent interchange signs survive both limits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} (R : Alphabet L)

theorem preserve {f : ℕ → List L → ℂ} {h : List L → ℂ}
    (t : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (h w)))
    (p : ∀ᶠ n in atTop, Ordered R (f n)) : Ordered R h := by
  constructor
  · exact tendsto_nhds_unique (t []) (tendsto_const_nhds.congr' (p.mono fun _ o => o.unit.symm))
  · intro w a
    exact tendsto_nhds_unique (t w)
      (tendsto_const_nhds.congr' (p.mono fun _ o => (o.even _ a).symm))
  · intro u v a b
    exact tendsto_nhds_unique (t (u ++ a :: b :: v)) ((tendsto_const_nhds.mul
      (t (u ++ b :: a :: v))).congr' (p.mono fun _ o => (o.swap u v a b).symm))

theorem inherit_order : InheritClaim := by
  intro L R D c v p b
  exact ⟨c,v,preserve R v (Eventually.of_forall (fun k => preserve R (c k) (p k))),b⟩

#print axioms OsReflection.preserve
#print axioms OsReflection.inherit_order
end OsReflection
