import XuGap.HighPointSpan
import XuGap.SpinWeight

/-!
# The scalar boost law from the finite spin representation at one point

The physical rotation into the reference coordinates is fixed before
the energy is chosen. Its output is retained as the unit-band component.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

open Real
variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}

variable {n : ℕ}

theorem spinBoost_axis (t : ℝ) {x : WeylPair} (h : x 1 = 0) :
    spinBoost t 0 x = (exp (t/2) : ℂ) • x := by
  funext i
  fin_cases i <;> simp [spinBoost,spinLine,spinOther,h]

theorem spinPowers_axis (m n : ℕ) (t : ℝ) {x y : WeylPair}
    (h : x 1 = 0) (k : y 1 = 0) :
    spinPowers m n (spinBoost t 0 x) (spinBoost t 0 y) =
      (exp (t*((m:ℝ)/2+(n:ℝ)/2)) : ℂ) • spinPowers m n x y := by
  rw [spinBoost_axis t h,spinBoost_axis t k]
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  unfold spinPowers
  rw [spin_scale m i.1,spin_scale n i.2,mul_mul_mul_comm,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,← exp_nat_mul,← exp_nat_mul,← exp_add]
  congr 3
  ring

structure SpinPointField (X : ContinuumSector S L ι) (m n : ℕ) where
  label : SpinSlots (m+1) (n+1) → ι
  odd : ∀ a, X.fields.parity (label a) = true
  linear : ∀ u v : S.resolution.smooth, ∃ l : SpinSlots (m+1) (n+1) →ₗ[ℂ] ℂ,
    ∀ a, (X.fields.form (label a)).read 0 u v = l a
  action : ∀ z : ℂ, ∃ (r : WeylPair →ₗ[ℂ] WeylPair) (R : Spatial ≃ₗᵢ[ℝ] Spatial),
    r (spinLine z) 1 = 0 ∧ ∀ E : ℝ, 0 < E → E ≤ 1 → ∃ g : L,
      X.action.Adapted g E R ∧ ∀ x y : WeylPair, ∀ u v : S.resolution.smooth,
        (X.mix g (label (spinPowers m n x y))).sum
          (fun i c => c * (X.fields.form i).read 0 u v) =
        (X.fields.form (label (spinPowers m n (spinBoost (-log (1/E)) 0 (r x))
          (spinBoost (-log (1/E)) 0 (conj (r (conj y))))))).read 0 u v

variable (a : SpinPointField X m n)

theorem SpinPointField.weight (z : ℂ) :
    X.OddWeight (a.label (extremal (m+1) (n+1) z)) ((m:ℝ)/2+(n:ℝ)/2) := by
  obtain ⟨r,R,hr,f⟩ := a.action z
  let A := spinPowers m n (r (spinLine z)) (conj (r (spinLine z)))
  refine ⟨a.label A,a.odd _,fun E he hu => ?_⟩
  obtain ⟨g,hg,h⟩ := f E he hu
  refine ⟨g,R,hg,fun u v => ?_⟩
  have hz : conj (spinLine (conj z)) = spinLine z := by
    funext i
    fin_cases i <;> simp [spinLine]
  have hn : conj (r (spinLine z)) 1 = 0 := by simp [hr]
  obtain ⟨l,hl⟩ := a.linear u v
  rw [← spin_extremal,h,hz,spinPowers_axis _ _ _ hr hn,hl,hl,map_smul,smul_eq_mul,
    neg_mul,exp_neg]

def SpinPointField.read : SpinSlots (m+1) (n+1) →ₗ[ℂ] ℝ → H →L[ℂ] H where
  toFun y E := originOp (X.fields.form (a.label y)) E
  map_add' x y := by
    funext E
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    obtain ⟨l,hl⟩ := a.linear ((S.input E).includeBand u) ((S.input E).includeBand v)
    simp only [originOp,Pi.add_apply,ContinuousLinearMap.add_apply,inner_add_right,
      physicalPoint_element,hl,map_add]
  map_smul' c x := by
    funext E
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    obtain ⟨l,hl⟩ := a.linear ((S.input E).includeBand u) ((S.input E).includeBand v)
    simp only [originOp,Pi.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_right,
      physicalPoint_element,hl,map_smul,RingHom.id_apply,smul_eq_mul]

theorem SpinPointField.high (h : 3 ≤ m+n) (y : SpinSlots (m+1) (n+1)) :
    a.read y ∈ X.highSpan := by
  have b : (3:ℝ) ≤ (m:ℝ) + n := by exact_mod_cast h
  exact X.extremal_span a.read (LinearMap.id) isOpen_univ univ_nonempty
    (fun z _ => ⟨_,_,by linarith, a.weight z,rfl⟩) y

#print axioms XuGap.spinBoost_axis
#print axioms XuGap.spinPowers_axis
#print axioms XuGap.SpinPointField.weight
#print axioms XuGap.SpinPointField.high

end XuGap
