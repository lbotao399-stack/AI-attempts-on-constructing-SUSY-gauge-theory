import TargetPlaneJets.Dressing

/-! Ordered frequency derivatives. The coordinates can be any real smooth position functions on one fixed box. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
def letter (b : Fin r → Chart d → ℝ) (i : Fin r) (x : Chart d) : ℂ :=
  Complex.I * b i x

def exponent (b : Fin r → Chart d → ℝ) (p : Chart r) (x : Chart d) : ℂ :=
  ∑ i, (p i:ℂ) * letter b i x

def factor (b : Fin r → Chart d → ℝ) (l : List (Fin r)) (x : Chart d) : ℂ :=
  (l.map fun i => letter b i x).prod

def amplitude (b : Fin r → Chart d → ℝ) (p : Chart r) (l : List (Fin r)) (x : Chart d) : ℂ :=
  factor b l x * Complex.exp (exponent b p x)

theorem exponent_add (b : Fin r → Chart d → ℝ) (p h : Chart r) (x : Chart d) :
    exponent b (p+h) x = exponent b p x + exponent b h x := by
  simp only [exponent,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]

theorem pure_phase (b : Fin r → Chart d → ℝ) (p : Chart r) (x : Chart d) :
    ‖Complex.exp (exponent b p x)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [exponent,letter,Complex.re_sum]

section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : P → Fin r → Chart d → ℝ} {p : P → Chart r}
  (hb : ∀ i, ContDiff ℝ ∞ (fun z : P × Chart d => b z.1 i z.2))
  (hp : ContDiff ℝ ∞ p)

include hb in
theorem letter_smooth (i : Fin r) :
    ContDiff ℝ ∞ (fun z : P × Chart d => letter (b z.1) i z.2) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hb i))

include hb in
theorem factor_smooth (l : List (Fin r)) :
    ContDiff ℝ ∞ (fun z : P × Chart d => factor (b z.1) l z.2) := by
  induction l with
  | nil => simpa [factor] using
      (contDiff_const (c:=(1:ℂ)) : ContDiff ℝ ∞ (fun _ : P × Chart d => (1:ℂ)))
  | cons i l ih =>
    simpa only [factor,List.map_cons,List.prod_cons] using (letter_smooth hb i).mul ih

include hb hp in
theorem exponent_smooth :
    ContDiff ℝ ∞ (fun z : P × Chart d => exponent (b z.1) (p z.1) z.2) := by
  apply ContDiff.sum
  intro i _
  exact (Complex.ofRealCLM.contDiff.comp (((contDiff_apply ℝ ℝ i).comp hp).comp contDiff_fst)).mul (letter_smooth hb i)

include hb hp in
theorem amplitude_smooth (l : List (Fin r)) :
    ContDiff ℝ ∞ (fun z : P × Chart d => amplitude (b z.1) (p z.1) l z.2) :=
  (factor_smooth hb l).mul (exponent_smooth hb hp).cexp
end

end
end TargetPlaneJets

#print axioms TargetPlaneJets.letter
#print axioms TargetPlaneJets.exponent
#print axioms TargetPlaneJets.factor
#print axioms TargetPlaneJets.amplitude
#print axioms TargetPlaneJets.exponent_add
#print axioms TargetPlaneJets.pure_phase
#print axioms TargetPlaneJets.letter_smooth
#print axioms TargetPlaneJets.factor_smooth
#print axioms TargetPlaneJets.exponent_smooth
#print axioms TargetPlaneJets.amplitude_smooth
