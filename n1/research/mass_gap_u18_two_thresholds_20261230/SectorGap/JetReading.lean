import SectorGap.JetBracket
import SectorGap.JetDerivative

/-!
# Reading the ordered color bracket on arbitrary classical fields

A representative is independent of the classical field and of the
size of its exterior algebra. The equality is tested on all smooth
fields. No field equation is imposed.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Jets

abbrev Fermion := (Φ : Smooth) → Fin Φ.size → Field
abbrev Tensor := Smooth → Field

def act (f : Tensor) (g : Fermion) : Fermion := fun Φ k x => cross (f Φ x) (g Φ k x)

def read (g : Fermion) (Φ : Smooth) (a : Fin 3) : Smooth.Grassmann Φ.size :=
  ExteriorAlgebra.ι ℂ (fun k => g Φ k 0 a)

def Represents (m : ℕ) (g : Fermion) : Prop :=
  ∃ Q : Triple, Rotates Q ∧ (∀ a, Q a ∈ grade m) ∧ ∀ Φ : Smooth, ∀ a, Φ.value (Q a) = read g Φ a

theorem Represents.add {m : ℕ} {g h : Fermion} (p : Represents m g) (q : Represents m h) :
    Represents m (g+h) := by
  obtain ⟨P,a,b,c⟩ := p
  obtain ⟨Q,d,e,f⟩ := q
  refine ⟨P+Q,a.add d,fun i => add_mem (b i) (e i),fun Φ i => ?_⟩
  rw [Pi.add_apply,map_add,c,f,read,read,← map_add]
  rfl

theorem orient_value (v w : Vector) (a : Fin 3) :
    ∑ i, ∑ j, orient a i j * (v i * w j) = cross v w a := by
  fin_cases a <;> norm_num [orient,PhysicalSector.triple_trace,Fin.sum_univ_three,cross,Matrix.cons_val_two] <;> ring

theorem bracket_value {f : Tensor} {g : Fermion} {P Q : Triple} (Φ : Smooth)
    (b : ∀ i, Φ.value (P i) = algebraMap ℂ _ (f Φ 0 i))
    (c : ∀ i, Φ.value (Q i) = read g Φ i) (a : Fin 3) :
    Φ.value (bracket P Q a) = read (act f g) Φ a := by
  have e : (fun k => act f g Φ k 0 a) =
      ∑ i, ∑ j, orient a i j • (f Φ 0 i • fun k => g Φ k 0 j) := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,act]
    exact (orient_value _ _ a).symm
  simp only [bracket,map_sum,map_smul,map_mul,b,c,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,read,e]

def gauge (ds : List (Fin 4)) (μ ν : Fin 4) : Tensor :=
  fun Φ => Φ.covs ds (Φ.curvature μ ν)

def spin (ds : List (Fin 4)) (α : Fin 4) : Fermion :=
  fun Φ k => Φ.covs ds (Φ.ψ k α)

theorem Represents.gauge_act {m : ℕ} {g : Fermion} (h : Represents m g)
    (ds : List (Fin 4)) (μ ν : Fin 4) :
    Represents (4 + 2 * ds.length + m) (act (gauge ds μ ν) g) := by
  obtain ⟨Q,k,b,c⟩ := h
  let p := Letter.curv ds μ ν
  refine ⟨bracket (base p) Q,(base_rotates p).bracket k,
    grade_bracket (fun i => grade_letter (p,i) trivial) b,fun Φ a => ?_⟩
  apply bracket_value Φ _ (c Φ)
  intro i
  exact FreeAlgebra.lift_ι_apply Φ.factor (p,i)

theorem spin_standard (ds : List (Fin 4)) (α : Fin 4) (h : ds = canonical ds) :
    Represents (3 + 2 * ds.length) (spin ds α) :=
  ⟨base (.gluino ds α),base_rotates _,fun a => grade_letter (.gluino ds α,a) h,
    fun Φ a => FreeAlgebra.lift_ι_apply Φ.factor (.gluino ds α,a)⟩

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.orient_value
#print axioms SectorGap.LocalOrder.Jets.bracket_value
#print axioms SectorGap.LocalOrder.Jets.Represents.gauge_act
#print axioms SectorGap.LocalOrder.Jets.spin_standard
