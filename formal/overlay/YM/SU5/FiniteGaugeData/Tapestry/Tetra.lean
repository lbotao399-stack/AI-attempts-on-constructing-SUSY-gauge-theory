import YM.SU5.FiniteGaugeData.Tapestry.Neutral
import YM.CF.Matter.Average
/-!
# Readings with exactly one fermion on a patch

For `SU(5)` a central element on a patch `D` multiplies a word by a phase that counts its fermions on `D`.
For `SU(2)` the center acts trivially on the adjoint. The four elements of `SU.tetra` replace it.
`Still` words have no fermion on `D`. A word with one fermion on `D` is `Averaged`: its four transforms add to zero.
A gauge invariant linear reading therefore vanishes on it.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 24000
noncomputable section
namespace YM.CF.Buffered.Afterglow.Tapestry
open Function SU Lat Lattice Cube Finset Wilson
open scoped Matrix BigOperators Classical
open Tulip Lifted Fock Satin Spire Skye Window
attribute [local instance] opCStarAlgebra
variable {K : Calibration} {S : Finset Cover} {D : Set Cover} {wide b c : Bool} {f g : Family K}

/-- The gauge transformation that is `t` on `D` and `1` elsewhere. -/
def spot (D : Set Cover) (t : E) : Cover → E := fun u => if u∈D then t else 1

/-- Words that no transformation on `D` changes. -/
def Still (S : Finset Cover) (D : Set Cover) (f : Family K) : Prop := ∀ t, Circular S (spot D t) f f
/-- Words whose four transforms on `D` add to zero. -/
def Averaged (wide : Bool) (S : Finset Cover) (D : Set Cover) (b : Bool) (f : Family K) : Prop :=
  ∃ G : Fin 4 → Family K, (∀ k, InTest K wide S b (G k)) ∧ (∀ k, Circular S (spot D (tetra k)) f (G k)) ∧ ∑ k, G k=0

lemma spot_off {x : Cover} {i : SpinIdx} {a : Slot} {t : E} (h : nodeC x∈S) (p : nodeC x∉D) {n : Side} (g : Seat n → E)
    (q : TraceGauge S (spot D t) g) : acts (tradew n g).val (basisC n x i a)=basisC n x i a := by
  rw [turn_basisC,q _ h]; simp [spot,if_neg p,Matrix.one_apply]

namespace Still
lemma one : Still S D (1:Family K) := fun _ _ _ _ _ => (map_one _).symm
lemma zero : Still S D (0:Family K) := fun _ _ _ _ _ => (map_zero _).symm
lemma smul (h : Still S D f) (z : ℂ) : Still S D (z • f) := fun t => (h t).scale _ S z
lemma add (h : Still S D f) (h' : Still S D g) : Still S D (f+g) := fun t => (h t).add _ S (h' t)
lemma mul (h : Still S D f) (h' : Still S D g) : Still S D (f*g) := fun t => (h t).mul _ S (h' t)
lemma creation {x : Cover} (i : SpinIdx) (a : Slot) (h : nodeC x∈S) (p : nodeC x∉D) : Still S D (creation K x i a) := by
  intro t m u q X
  change create _=twist _ (create _); rw [twist_create,spot_off h p u q]
lemma removal {x : Cover} (i : SpinIdx) (a : Slot) (h : nodeC x∈S) (p : nodeC x∉D) : Still S D (removal K x i a) := by
  intro t m u q X
  change Fock.remove _=twist _ (Fock.remove _); rw [twist_remove,spot_off h p u q]
end Still

namespace Averaged
lemma zero : Averaged wide S D b (0:Family K) :=
  ⟨0,fun _ => .zero,fun _ _ _ _ _ => (map_zero _).symm,by simp⟩
lemma smul (h : Averaged wide S D b f) (z : ℂ) : Averaged wide S D b (z • f) := by
  obtain ⟨G,p,q,e⟩ := h
  exact ⟨fun k => z • G k,fun k => .smul z (p k),fun k => (q k).scale _ S z,by rw [← Finset.smul_sum,e,smul_zero]⟩
lemma add (h : Averaged wide S D b f) (h' : Averaged wide S D b g) : Averaged wide S D b (f+g) := by
  obtain ⟨G,p,q,e⟩ := h; obtain ⟨G',p',q',e'⟩ := h'
  exact ⟨fun k => G k+G' k,fun k => .add (p k) (p' k),fun k => (q k).add _ S (q' k),by rw [Finset.sum_add_distrib,e,e',add_zero]⟩
lemma mul_still (h : Averaged wide S D b f) (h' : Still S D g) (t : InTest K wide S c g) : Averaged wide S D (b.xor c) (f*g) := by
  obtain ⟨G,p,q,e⟩ := h
  exact ⟨fun k => G k*g,fun k => .mul (p k) t,fun k => (q k).mul _ S (h' _),by rw [← Finset.sum_mul,e,zero_mul]⟩
lemma still_mul (h : Averaged wide S D b f) (h' : Still S D g) (t : InTest K wide S c g) : Averaged wide S D (c.xor b) (g*f) := by
  obtain ⟨G,p,q,e⟩ := h
  exact ⟨fun k => g*G k,fun k => .mul t (p k),fun k => (h' _).mul _ S (q k),by rw [← Finset.mul_sum,e,mul_zero]⟩
lemma tetra_inverse (i j : Slot) : ∑ k, star ((matter ((tetra k)⁻¹)).val i j)=0 := by
  have h (k) : star ((matter ((tetra k)⁻¹)).val i j)=(matter (tetra k)).val j i := by
    rw [map_inv]; change star (star (matter (tetra k)).val i j)=_; rw [Matrix.star_apply,star_star]
  simp_rw [h]; exact tetra_entry j i
lemma removal {x : Cover} {i : SpinIdx} (a : Slot) (hp : i∉plusHalf) (h : nodeC x∈S) (p : nodeC x∈D) :
    Averaged wide S D true (removal K x i a) := by
  let C (k : Fin 4) (j : Slot) : ℂ := (matter ((tetra k)⁻¹)).val j a
  refine ⟨fun k => ∑ j, star (C k j) • Buffered.removal K x i j,fun k => InTest.sum _ _ fun j _ => .smul _ (.remover _ hp h),
    fun k m u q X => ?_,?_⟩
  · have e : (∑ j, star (C k j) • Buffered.removal K x i j) m X=Fock.remove (∑ j, C k j • basisC (K.c m) x i j) := by
      unfold Fock.remove; simp_rw [Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,star_sum,star_smul]; rfl
    have s := summonBasisC (K.c m) u x i a
    rw [q _ h,show spot D (tetra k) (nodeC x)=tetra k from if_pos p] at s
    change Fock.remove (basisC (K.c m) x i a)=twist _ ((∑ j, star (C k j) • Buffered.removal K x i j) m X)
    rw [e,twist_remove]; exact congrArg Fock.remove s.symm
  · rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
    exact Finset.sum_eq_zero fun j _ => by rw [show ∑ k, star (C k j)=0 from tetra_inverse j a,zero_smul]
end Averaged
end YM.CF.Buffered.Afterglow.Tapestry
