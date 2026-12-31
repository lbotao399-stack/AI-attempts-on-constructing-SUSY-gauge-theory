import ChargeLimit.Locality
import ChargeLimit.Primitive

/-! Current and adjoint at finite radius. We only use real linearity
for the test-function identities, so both chiralities use the same lemmas. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {A B C : Op T}

lemma Adj.unique (h : Adj A B) (k : Adj A C) : B = C := by
  apply LinearMap.ext
  intro u
  have he : ⟪(B u:T.H) - (C u:T.H),(B u:T.H) - (C u:T.H)⟫_ℂ = 0 := by
    rw [inner_sub_left]
    change ⟪(B u:T.H),((B u-C u:T.domain):T.H)⟫_ℂ -
      ⟪(C u:T.H),((B u-C u:T.domain):T.H)⟫_ℂ = 0
    rw [h _ _, k _ _, sub_self]
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp he))

/-- Real-linear field combinations with odd spin. The mirror constructor
allows adjoints, even on test functions that are not real. -/
inductive OddForm (T : QuantumTheory) : (Test → Op T) → Prop where
  | zero : OddForm T (fun _ => 0)
  | field (l : Paper.Field) (h : parity l = true) : OddForm T (T.field l)
  | add {A B : Test → Op T} (h : OddForm T A) (k : OddForm T B) : OddForm T (fun f => A f + B f)
  | smul {A : Test → Op T} (z : ℂ) (h : OddForm T A) : OddForm T (fun f => z • A f)
  | conj {A : Test → Op T} (h : OddForm T A) : OddForm T (fun f => A (mirror f))

namespace OddForm
variable {F : Test → Op T}

lemma sum {ι : Type*} (s : Finset ι) {A : ι → Test → Op T}
    (h : ∀ i ∈ s, OddForm T (A i)) : OddForm T (fun f => ∑ i ∈ s, A i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OddForm.zero (T:=T)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (by simp)) (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma dagger_odd (T : QuantumTheory) (l : Paper.Field) (hp : parity l = true) :
    OddForm T (dagger T l) := by
  unfold dagger
  apply sum
  intro m _
  by_cases he : parity m = parity l
  · exact .smul _ (.conj (.field m (he.trans hp)))
  · simp only [conjugation_zero _ _ he,zero_smul]
    exact .zero

lemma sub (h : OddForm T F) (W : Kinematics T) (f g : Test) : F (f-g) = F f - F g := by
  induction h generalizing f g with
  | zero => simp
  | field l _ => exact LinearMap.ext fun u => field_sub W l _ _ u
  | add _ _ ih ik => simp only [ih,ik]; abel
  | smul z _ ih => simp only [ih,smul_sub]
  | conj _ ih =>
    have he : mirror (f-g) = mirror f - mirror g := by ext x; simp
    simp only [he,ih]

lemma at_zero (h : OddForm T F) (W : Kinematics T) : F 0 = 0 := by
  simpa using h.sub W 0 0

lemma graded (h : OddForm T F) (W : Kinematics T) (f : Test) : Graded W true (F f) := by
  induction h generalizing f with
  | zero => intro u; simp
  | field l hp => rw [← hp]; exact turn_field W l f
  | add _ _ ih ik => exact (ih f).add (ik f)
  | smul z _ ih => exact (ih f).smul z
  | conj _ ih => exact ih _

lemma localAt (h : OddForm T F) {a : Spatial} {r : ℝ} {f : Test} (hf : Within a r f) :
    LocalAt T a r true (F f) := by
  induction h generalizing f with
  | zero => exact .zero _
  | field l hp => rw [← hp]; exact .field l hf
  | add _ _ ih ik => exact (ih hf).add (ik hf)
  | smul z _ ih => exact .smul z (ih hf)
  | conj _ ih => exact ih (fun x hx => hf _ (by rwa [mirror_support] at hx))

lemma acts (h : OddForm T F) (G : Energy T) {f : ℕ → Test} (hf : TestGrowth f) :
    G.E.Acts (fun n => F (f n)) (fun n => F (f n)) := by
  induction h generalizing f with
  | zero => exact Scale.Acts.zero _
  | field l _ => exact (G.bounded l).same hf
  | add _ _ ih ik => exact (ih hf).add (ik hf)
  | smul z _ ih => exact (ih hf).smul z
  | conj _ ih =>
    apply ih
    intro i j
    simpa using hf i j

lemma translate (h : OddForm T F) (W : Kinematics T) (a : Spatial)
    (f : Test) (u : T.domain) :
    move W a (F f u) = F (f.compSubConstCLM ℂ (point a)) (move W a u) := by
  induction h generalizing f with
  | zero => simp
  | field l _ => exact move_field W a l f u
  | add _ _ ih ik => simp only [LinearMap.add_apply,map_add,ih f,ik f]
  | smul z _ ih => simp only [LinearMap.smul_apply,map_smul,ih f]
  | conj _ ih =>
    have he : mirror (f.compSubConstCLM ℂ (point a)) =
        (mirror f).compSubConstCLM ℂ (point a) := by ext x; rfl
    simp only [he,ih]

end OddForm

def conserved (T : QuantumTheory) (z y : ℂ) : Prop :=
  ∀ α (F : Test) (dF : Fin 4 → Test),
    (∀ μ x, dF μ x = fderiv ℝ F x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.supercurrent z y μ α (dF μ) = 0

def currentStar (T : QuantumTheory) (z y : ℂ) (μ α : Fin 4) (f : Test) : Op T :=
  ∑ ρ, ∑ σ, ∑ β, star ((z • (diracGamma ρ * diracGamma σ * diracGamma μ) +
    y • (diracGamma μ * diracGamma ρ * diracGamma σ)) α β) • dagger T (.strength ρ σ β) f

theorem current_adj (W : Kinematics T) (z y : ℂ) (μ α : Fin 4) (f : Test) :
    Adj (T.supercurrent z y μ α f) (currentStar T z y μ α f) := by
  unfold QuantumTheory.supercurrent currentStar
  iterate 3
    apply Adj.sum
    intro _ _
  exact (field_adj W _ _).smul _

theorem current_odd (T : QuantumTheory) (z y : ℂ) (μ α : Fin 4) :
    OddForm T (T.supercurrent z y μ α) := by
  unfold QuantumTheory.supercurrent
  iterate 3
    apply OddForm.sum
    intro _ _
  exact .smul _ (.field _ rfl)

theorem star_odd (T : QuantumTheory) (z y : ℂ) (μ α : Fin 4) :
    OddForm T (currentStar T z y μ α) := by
  unfold currentStar
  iterate 3
    apply OddForm.sum
    intro _ _
  exact .smul _ (OddForm.dagger_odd _ _ rfl)

structure Current (T : QuantumTheory) where
  S : Fin 4 → Test → Op T
  odd : ∀ μ, OddForm T (S μ)
  div : ∀ F, ∑ μ, S μ (partialTest F μ) = 0

variable {z y : ℂ}

def direct (h : conserved T z y) (α : Fin 2) : Current T where
  S μ := T.supercurrent z y μ (Fin.castAdd 2 α)
  odd μ := current_odd T z y μ _
  div F := h _ _ _ (partial_eq F)

def opposite (W : Kinematics T) (h : conserved T z y) (α : Fin 2) : Current T where
  S μ := currentStar T z y μ (Fin.castAdd 2 α)
  odd μ := star_odd T z y μ _
  div F := by
    have ha := Adj.sum Finset.univ (fun μ _ =>
      current_adj W z y μ (Fin.castAdd 2 α) (partialTest F μ))
    rw [h _ _ _ (partial_eq F)] at ha
    exact ha.unique (Adj.zero _)

def Current.J (K : Current T) : Family Profile T.domain := fun h n => K.S 3 (h n)

end ChargeLimit.Physical
