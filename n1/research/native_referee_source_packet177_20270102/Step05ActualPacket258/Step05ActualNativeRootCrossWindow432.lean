import Step05ActualNativeFiniteWindowSum432
import Step05ActualNativeFixedNumberedRootMass432

/-! Compare complete native rooted coefficients at a fixed ordered tuple.
The common window uses exact embeddings; the two exterior errors are
paid from the original pinned masses, never from the number of roots. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R S W I J X Y:Type} [Fintype R] [Fintype S] [Fintype W]
  [Fintype I] [Fintype J] [DecidableEq R] [DecidableEq S]
  [DecidableEq I] [DecidableEq J] [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {k:ℕ}

theorem rawTopNativeRootCrossWindow432
    (e:W↪R)(f:W↪S)(r0:R→X)(s0:S→Y)(i0:I→X)(j0:J→Y)
    (ρ B D E:ℝ)(hρ:0≤ρ)
    (T:R→(Fin k→I)→ℝ)(U:S→(Fin k→J)→ℝ)
    (q:Fin k→I)(p:Fin k→J)(a:Fin k)
    (hT:rawTopNativePinnedTensorMass432 r0 i0 ρ T a (q a)≤B)
    (hU:rawTopNativePinnedTensorMass432 s0 j0 ρ U a (p a)≤B)
    (hFarT:∀r∈(Finset.univ:Finset R)\(Finset.univ.image e),D≤dist (r0 r) (i0 (q a)))
    (hFarU:∀r∈(Finset.univ:Finset S)\(Finset.univ.image f),D≤dist (s0 r) (j0 (p a)))
    (hE:∀w:W,|T (e w) q-U (f w) p|≤E):
    |(∑r:R,T r q)-(∑r:S,U r p)|≤(Fintype.card W:ℝ)*E+2*B*Real.exp (-ρ*D):=by
  classical
  rw [rawTopNativeFiniteWindowSplit432 e (fun r=>T r q),rawTopNativeFiniteWindowSplit432 f (fun r=>U r p)]
  have ht:=rawTopNativeFixedNumberedRootTail432 r0 i0 ρ hρ T B D a q _ hT hFarT
  have hu:=rawTopNativeFixedNumberedRootTail432 s0 j0 ρ hρ U B D a p _ hU hFarU
  have h1:|(∑w:W,T (e w) q)-(∑w:W,U (f w) p)|≤(Fintype.card W:ℝ)*E:=by
    rw [←Finset.sum_sub_distrib]
    calc
      _≤∑w:W,|T (e w) q-U (f w) p|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_w:W,E:=Finset.sum_le_sum (fun w _=>hE w)
      _=_:=by rw [Finset.sum_const,nsmul_eq_mul];simp
  have h2:|(∑r∈(Finset.univ:Finset R)\(Finset.univ.image e),T r q)|≤B*Real.exp (-ρ*D):=
    (Finset.abs_sum_le_sum_abs _ _).trans ht
  have h3:|(∑r∈(Finset.univ:Finset S)\(Finset.univ.image f),U r p)|≤B*Real.exp (-ρ*D):=
    (Finset.abs_sum_le_sum_abs _ _).trans hu
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp h1).1,(abs_le.mp h2).1,(abs_le.mp h3).2],
    by linarith [(abs_le.mp h1).2,(abs_le.mp h2).2,(abs_le.mp h3).1]⟩)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRootCrossWindow432
