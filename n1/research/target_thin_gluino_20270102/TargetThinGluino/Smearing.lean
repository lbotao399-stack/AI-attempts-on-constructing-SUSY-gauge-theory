import TargetThinGluino.Subspace
import TargetThinGluino.BothSides

/-! Retain the original signed two-seam smearing. There is no assumption that the field used to represent one slot itself transforms as a label. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

abbrev SiteRead (N : ℕ+) := Lattice N → Links N → Grassmann N

def smearOne {N : ℕ+} (d : ℝ) (f : Test) (A : SiteRead N) (U : Links N) :
    Grassmann N :=
  ∑ x : Lattice N, ((d / N : ℝ) : ℂ)^4 •
    (wrapped d true f (position (d / N) x) • A x U +
     wrapped d false f (position (d / N) x) • gluinoParity (A x U))

def inContext (X : RawArray p K Z) (m n : ℕ) (l w : Word X.R)
    (f : Test) (A : SiteRead (K m n)) (U : Links (K m n)) : Grassmann (K m n) :=
  insertion X m n l U * (smearOne (p m) f A U * insertion X m n w U)

theorem splice (X : RawArray p K Z) (m n : ℕ) (l w : Word X.R)
    (f : Test) (v : X.R) :
    insertion X m n (l ++ (v,f) :: w) = inContext X m n l w f (X.Φ m n v) := by
  funext U
  simp only [inContext, insertion, List.map_append, List.prod_append, List.map_cons,
    List.prod_cons, smearOne, X.parity]

theorem smear_sub {N : ℕ+} (d : ℝ) (f : Test) (A B : SiteRead N) (U : Links N) :
    smearOne d f (A - B) U = smearOne d f A U - smearOne d f B U := by
  unfold smearOne
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.sub_apply, map_sub, smul_sub, smul_add]
  abel

theorem smear_zero {N : ℕ+} (d : ℝ) (f : Test) (U : Links N) :
    smearOne d f 0 U = 0 := by simp [smearOne]

end
end TargetThinGluino

#print axioms TargetThinGluino.SiteRead
#print axioms TargetThinGluino.smearOne
#print axioms TargetThinGluino.inContext
#print axioms TargetThinGluino.splice
#print axioms TargetThinGluino.smear_sub
#print axioms TargetThinGluino.smear_zero
