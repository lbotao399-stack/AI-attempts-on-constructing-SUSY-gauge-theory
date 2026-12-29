import D4Bridge.GramGap

/-! A complex parameter whose real points are physical spin transformations and whose value at i acts on the dotted column alone. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

variable [MeasurableSpace Λ] (B : SpinKinematics Z.action)

def spinEntire (L : ℂ → Module.End ℂ WeylPair) : Prop :=
  ∀ u i, Differentiable ℂ (fun z => L z u i)

theorem spinEntire.product {L M : ℂ → Module.End ℂ WeylPair}
    (a : spinEntire L) (b : spinEntire M) : spinEntire (fun z => L z * M z) := by
  intro u i
  have h (x : WeylPair) (z : ℂ) :
      L z x i = x 0 * L z (spinUnit 0) i + x 1 * L z (spinUnit 1) i := by
    have e : x = x 0 • spinUnit 0 + x 1 • spinUnit 1 := by
      ext j
      fin_cases j <;> simp [spinUnit,Pi.single_apply]
    conv_lhs => rw [e]
    simp
  simp only [Module.End.mul_apply, h (M _ _)]
  exact ((b u 0).mul (a _ i)).add ((b u 1).mul (a _ i))

theorem dotted_product (L M : Module.End ℂ WeylPair) :
    dottedMap (L * M) = dottedMap L * dottedMap M := by
  ext x i
  simp [dottedMap]

def rightPass (M : Module.End ℂ WeylPair) : Prop :=
  ∃ (L D : ℂ → Module.End ℂ WeylPair) (g : ℝ → Λ),
    spinEntire L ∧ spinEntire D ∧ (∀ t : ℝ, L t = B.matrix (g t)) ∧
    (∀ t : ℝ, D t = dottedMap (B.matrix (g t))) ∧
    L Complex.I = 1 ∧ D Complex.I = dottedMap M

theorem rightPass.mul {L M : Module.End ℂ WeylPair}
    (a : rightPass B L) (b : rightPass B M) : rightPass B (L*M) := by
  obtain ⟨p,q,g,hp,hq,pg,qg,ep,eq⟩ := a
  obtain ⟨r,s,h,hr,hs,rh,sh,er,es⟩ := b
  refine ⟨fun z => p z * r z,fun z => q z * s z,fun t => g t * h t,
    hp.product hr,hq.product hs,?_,?_,?_,?_⟩
  · intro t
    simp only [pg,rh,map_mul]
  · intro t
    simp only [qg,sh,map_mul,dotted_product]
  · simp only [ep,er,one_mul]
  · simp only [eq,es,dotted_product]

#print axioms XuGap.NativeSchwartz.spinEntire
#print axioms XuGap.NativeSchwartz.spinEntire.product
#print axioms XuGap.NativeSchwartz.dotted_product
#print axioms XuGap.NativeSchwartz.rightPass
#print axioms XuGap.NativeSchwartz.rightPass.mul
end XuGap.NativeSchwartz
