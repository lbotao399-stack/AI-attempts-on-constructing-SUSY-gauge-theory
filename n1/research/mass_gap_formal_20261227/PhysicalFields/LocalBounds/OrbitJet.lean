import LocalBounds.ComplexJet
/-! Differentiate the conjugate slots of a finite tensor orbit.
A tangent matrix X is recorded in dotted coordinates, so the
actual group path has entry derivatives conjugate to X. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

def Compose.dottedTangent (P : ℂ → SL2) (X : Mat2) : Prop :=
  P 0 = 1 ∧ ∀ i j, complexJet (fun u => (P u : Mat2) i j) (conj (X i j)) 0

def Compose.dottedChange (f : ℂ → V) (x : V) : Prop :=
  ∀ l : V →ₗ[ℂ] ℂ, ∃ a : ℂ, complexJet (fun z => l (f z)) a (l x)

theorem Compose.change_unique {f : ℂ → V} (h : dottedChange f x) (k : dottedChange f y) :
    x = y := by
  apply separate_linear
  intro l
  exact jet_unique (h l).choose_spec (k l).choose_spec

theorem Compose.change_const (x : V) : dottedChange (fun _ => x) 0 := by
  intro l
  exact ⟨0,by rw [map_zero]; exact jet_const _⟩

theorem Compose.change_add {f g : ℂ → V} (h : dottedChange f x) (k : dottedChange g y) :
    dottedChange (fun z => f z + g z) (x+y) := by
  intro l
  obtain ⟨a,ha⟩ := h l
  obtain ⟨b,hb⟩ := k l
  simp only [map_add]
  exact ⟨a+b,jet_add ha hb⟩

theorem Compose.change_smul {f : ℂ → V} (h : dottedChange f x) (c : ℂ) :
    dottedChange (fun z => c • f z) (c • x) := by
  intro l
  obtain ⟨a,ha⟩ := h l
  simp only [map_smul,smul_eq_mul]
  exact ⟨c*a,jet_const_mul c ha⟩

theorem Compose.change_map {G : Type} [AddCommGroup G] [Module ℂ G]
    {f : ℂ → V} (h : dottedChange f x) (l : V →ₗ[ℂ] G) :
    dottedChange (fun z => l (f z)) (l x) :=
  fun k => h (k.comp l)

theorem Compose.change_sum {ι : Type} (s : Finset ι) (f : ι → ℂ → V) (d : ι → V)
    (h : ∀ i, dottedChange (f i) (d i)) :
    dottedChange (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using change_const (0:V)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using change_add (h i) ih

theorem Compose.change_vector {f : ℂ → ℂ} {a b : ℂ} (h : complexJet f a b) (x : V) :
    dottedChange (fun u => f u • x) (b • x) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact ⟨a*l x,by simpa only [mul_zero,add_zero] using jet_mul h (jet_const (l x))⟩

def Compose.entrySlope (j : entryIndex) : Mat2 →ₗ[ℂ] ℂ where
  toFun X := if j.1 then X j.2.2 j.2.1 else 0
  map_add' _ _ := by split <;> simp
  map_smul' _ _ := by split <;> simp

theorem Compose.entry_jet (h : dottedTangent P X) (j : entryIndex) :
    ∃ a, complexJet (fun z => slotEntry (P z) j) a (entrySlope j X) := by
  rcases j with ⟨b,i,k⟩
  cases b
  · exact ⟨_,h.2 k i⟩
  · exact ⟨_,by simpa only [starRingEnd_self_apply] using jet_star (h.2 k i)⟩

theorem Compose.word_jet (w : List entryIndex) :
    ∃ L : Mat2 →ₗ[ℂ] ℂ, ∀ P X, dottedTangent P X →
      ∃ a, complexJet (fun z => entryProduct (P z) w) a (L X) := by
  induction w with
  | nil => exact ⟨0,fun _ _ _ => ⟨0,jet_const 1⟩⟩
  | cons j w ih =>
    obtain ⟨L,d⟩ := ih
    refine ⟨entryProduct 1 w • entrySlope j + slotEntry 1 j • L,?_⟩
    intro P X h
    obtain ⟨a,ha⟩ := entry_jet h j
    obtain ⟨b,hb⟩ := d P X h
    have m := jet_mul ha hb
    rw [h.1,mul_comm (entrySlope j X)] at m
    exact ⟨_,m⟩

theorem Compose.orbit_jet (poly : tensorOrbits A) (x : V) :
    ∃ D : Mat2 →ₗ[ℂ] V, ∀ P X, dottedTangent P X →
      dottedChange (fun u => A (P u) x) (D X) := by
  obtain ⟨n,w,c,eq⟩ := poly x
  choose L d using fun i => word_jet (w i)
  refine ⟨∑ i, (L i).smulRight (c i),?_⟩
  intro P X h
  simp only [eq,LinearMap.sum_apply,LinearMap.smulRight_apply]
  exact change_sum Finset.univ (fun i u => entryProduct (P u) (w i) • c i)
    (fun i => L i X • c i) fun i => change_vector (d i P X h).choose_spec _

#print axioms XuGap.Compose.change_unique
#print axioms XuGap.Compose.change_const
#print axioms XuGap.Compose.change_add
#print axioms XuGap.Compose.change_smul
#print axioms XuGap.Compose.change_map
#print axioms XuGap.Compose.change_sum
#print axioms XuGap.Compose.change_vector
#print axioms XuGap.Compose.entry_jet
#print axioms XuGap.Compose.word_jet
#print axioms XuGap.Compose.orbit_jet
end XuGap
