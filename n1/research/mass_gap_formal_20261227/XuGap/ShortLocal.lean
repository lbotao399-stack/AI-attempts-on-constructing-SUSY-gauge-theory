import XuGap.ShortLinear

/-!
# Complex coefficients on pairs of local vectors

The second column uses the conjugate coefficient. Both vectors must
still come from the same approximating core polynomial.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Ω : H} {e : GapScale}
    {D B A : ℝ → H →L[ℂ] H} {m k n : ℕ} {C K L : ℝ}
    {f : TimeTest} {p : Bool} {r : ℝ}
    {h : SliceGrowth D m C} {g : SliceGrowth B k K} {a : SliceGrowth A n L}
variable {ι : Type} {F : ContinuumFields J.resolution ι}
    {hg : J.cut 0 Ω = Ω}

section
variable {U : UnitResolution H} {G : ContinuumFields U ι} {O : Set Momentum}
    {x : U.smooth} {u v u' v' : H}

theorem LocalVector.plus (h : LocalVector G O p x u v) (g : LocalVector G O p x u' v') :
    LocalVector G O p x (u+u') (v+v') :=
  (localReadings G O p x).topologicalClosure.add_mem
    (show (u,v) ∈ (localReadings G O p x).topologicalClosure from h)
    (show (u',v') ∈ (localReadings G O p x).topologicalClosure from g)

theorem LocalVector.scaled (h : LocalVector G O p x u v) (z : ℂ) :
    LocalVector G O p x (z • u) (conj z • v) := by
  obtain ⟨a,ha,ta⟩ := mem_closure_iff_seq_limit.mp h
  refine LocalVector.limit (f := fun i => z • (a i).1) (g := fun i => conj z • (a i).2)
    (fun i => ?_) (ta.fst_nhds.const_smul z) (ta.snd_nhds.const_smul _)
  obtain ⟨A,b,w⟩ := ha i
  simp only [w]
  exact LocalCorePair.localize (A := A.scaled z) ⟨.scale _ b.1,.scale _ b.2⟩ x

end

theorem SliceLocalized.plus (d : SliceLocalized J e hg h F r p f)
    (b : SliceLocalized J e hg g F r p f) (eq : A = D + B) :
    SliceLocalized J e hg a F r p f := by
  intro y v
  have ae : adjointSlice A = adjointSlice D + adjointSlice B := by
    funext c
    simp only [adjointSlice,eq,Pi.add_apply,map_add]
  rw [J.column_plus e hg h g a f y eq,J.column_plus e hg h.star g.star a.star f y ae,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
  exact (d y v).plus (b y v)

theorem SliceLocalized.scaled (d : SliceLocalized J e hg h F r p f)
    (z : ℂ) (eq : A = z • D) : SliceLocalized J e hg a F r p f := by
  intro y v
  have ae : adjointSlice A = conj z • adjointSlice D := by
    funext c
    simp only [adjointSlice,eq,Pi.smul_apply,map_smulₛₗ]
  rw [J.column_scale e hg h a f y z eq,J.column_scale e hg h.star a.star f y _ ae,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply]
  exact (d y v).scaled z

#print axioms XuGap.LocalVector.plus
#print axioms XuGap.LocalVector.scaled
#print axioms XuGap.SliceLocalized.plus
#print axioms XuGap.SliceLocalized.scaled

end XuGap
