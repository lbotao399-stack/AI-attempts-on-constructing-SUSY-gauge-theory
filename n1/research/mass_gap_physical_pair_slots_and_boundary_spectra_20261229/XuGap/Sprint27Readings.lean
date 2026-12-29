import XuGap.Sprint27MagneticSource
import XuGap.Sprint27MeasuredTree

/-!
# Occupied Readings (2) on the supplied chain

Pair every terminal word at the held configuration with the conjugate
test coefficient. Local integrability at the held links is explicit.
No choice of a reference, division, or logarithm enters this identity.
-/

noncomputable section
namespace XuGap.Sprint27
open MeasureTheory
open scoped ComplexConjugate
open XuGap.MagneticGrid (Chain Bond State)
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure slotCount)
variable {n m k : ℕ} {I : Type} [Fintype I]

def bondTerm (z : Chain n m) (w : Bond m k) (F : Path (.step z w) → ℂ)
    (Y : Config k) (X : Config m) :=
  pathComplex z (fun h => F (h,Y)) X * (w.read X Y : ℂ)

/-- The precise sufficient integrability conditions for a nested integral
at a held configuration. No regularity of an arbitrary higher word is inferred
just from the normalization of the bonds. -/
def Valid (z : Chain n m) : (Path z → ℂ) → Config m → Prop :=
  Chain.rec (motive := fun j t => (Path t → ℂ) → Config j → Prop)
    (fun _ _ => True)
    (fun {i _} t w prev F Y =>
      (∀ X, prev (fun h => F (h,Y)) X) ∧ Integrable (bondTerm t w F Y) (linkMeasure i)) z

theorem complex_step (z : Chain n m) (w : Bond m k) (F : Path (.step z w) → ℂ)
    (Y : Config k) (hi : Integrable (bondTerm z w F Y) (linkMeasure m)) :
    pathComplex (.step z w) F Y = ∫ X, bondTerm z w F Y X ∂linkMeasure m := by
  have r (X : Config m) : RCLike.re (bondTerm z w F Y X) =
      pathOut z (fun h => (F (h,Y)).re) X * w.read X Y := by
    change (bondTerm z w F Y X).re = _
    simp [bondTerm, pathComplex]
  have i (X : Config m) : RCLike.im (bondTerm z w F Y X) =
      pathOut z (fun h => (F (h,Y)).im) X * w.read X Y := by
    change (bondTerm z w F Y X).im = _
    simp [bondTerm, pathComplex]
  rw [← integral_re_add_im hi]
  simp_rw [r,i]
  rfl

theorem path_pairing (z : Chain n m) (F : I → Path z → ℂ) (c : I → ℂ)
    (Y : Config m) (hv : ∀ i, Valid z (F i) Y) :
    pathComplex z (fun h => ∑ i, c i * F i h) Y =
      ∑ i, c i * pathComplex z (F i) Y := by
  induction z with
  | stay =>
    have e (f : Path (.stay n) → ℂ) :
        pathComplex (.stay n) f Y = f Y := Complex.re_add_im _
    simp_rw [e]
  | @step m k z w ih =>
    have finer (i : I) (X : Config m) : Valid z (fun h => F i (h,Y)) X := (hv i).1 X
    have hi (i : I) : Integrable (bondTerm z w (F i) Y) (linkMeasure m) := (hv i).2
    have e : bondTerm z w (fun h => ∑ i, c i * F i h) Y =
        fun X => ∑ i, c i * bondTerm z w (F i) Y X := by
      funext X
      unfold bondTerm
      rw [ih (fun i h => F i (h,Y)) X (fun i => finer i X), Finset.sum_mul]
      simp only [mul_assoc]
    have reg (i : I) (_ : i ∈ Finset.univ) :
        Integrable (fun X => c i * bondTerm z w (F i) Y X) (linkMeasure m) :=
      (hi i).const_mul _
    rw [complex_step z w _ Y (by rw [e]; exact integrable_finset_sum _ reg), e,
      integral_finset_sum _ reg]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, complex_step z w _ Y (hi i)]

variable {T V W α : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [MeasurableSpace α] {z : Chain n m}

def atLabel (aux : Aux z α V W) (J : List (Module.Dual ℂ T)) (L : List (PairData V))
    (p : Config n → Grass (T × V)) (K : List (Module.Dual ℂ W)) (h : Path z) (u : α) :=
  coeff K (extract J (reset L (aux.column h u) (p (start z h))))

def atPath (aux : Aux z α V W) (g : Config n → ℂ) (J : List (Module.Dual ℂ T))
    (L : List (PairData V)) (p : Config n → Grass (T × V)) (K : List (Module.Dual ℂ W))
    (h : Path z) :=
  g (start z h) * ∫ u, atLabel aux J L p K h u ∂aux.law h

theorem held_pairing (aux : Aux z α V W) (g : Config n → ℂ) (J : List (Module.Dual ℂ T))
    (L : List (PairData V)) (p : Config n → Grass (T × V))
    (K : I → List (Module.Dual ℂ W)) (c : I → ℂ) (Y : Config m)
    (hl : ∀ h i, Integrable (atLabel aux J L p (K i) h) (aux.law h))
    (hv : ∀ i, Valid z (atPath aux g J L p (K i)) Y) :
    (∑ i, conj (c i) * held aux g J L p (K i) Y) =
      pathComplex z (fun h => g (start z h) * ∫ u,
        ∑ i, conj (c i) * atLabel aux J L p (K i) h u ∂aux.law h) Y := by
  change (∑ i, conj (c i) * pathComplex z (atPath aux g J L p (K i)) Y) = _
  rw [← path_pairing z (fun i => atPath aux g J L p (K i)) (fun i => conj (c i)) Y hv]
  apply congrArg (fun f => pathComplex z f Y)
  funext h
  have reg (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun u => conj (c i) * atLabel aux J L p (K i) h u) (aux.law h) :=
    (hl h i).const_mul _
  rw [integral_finset_sum _ reg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, atPath, mul_left_comm]

/-- All increasing terminal words, including the empty one. A test is any
actual terminal state in the magnetic occupation space. -/
theorem occupied_readings (aux : Aux z α V (Fine m)) (g : Config n → ℂ)
    (J : List (Module.Dual ℂ T)) (L : List (PairData V)) (p : Config n → Grass (T × V))
    (ξ : State m) (Y : Config m)
    (hl : ∀ h (s : Finset (Fin (slotCount m))),
      Integrable (atLabel aux J L p (labels s) h) (aux.law h))
    (hv : ∀ s : Finset (Fin (slotCount m)), Valid z (atPath aux g J L p (labels s)) Y) :
    (∑ s : Finset (Fin (slotCount m)), conj (coeff (labels s) (phi ξ)) *
      held aux g J L p (labels s) Y) =
    pathComplex z (fun h => g (start z h) * ∫ u,
      ∑ s : Finset (Fin (slotCount m)), conj (phiRead ξ (s.sort (· ≤ ·))) *
        atLabel aux J L p (labels s) h u ∂aux.law h) Y := by
  simp_rw [phi_coeff]
  exact held_pairing aux g J L p labels (fun s => phiRead ξ (s.sort (· ≤ ·))) Y hl hv

end XuGap.Sprint27
end

#print axioms XuGap.Sprint27.complex_step
#print axioms XuGap.Sprint27.path_pairing
#print axioms XuGap.Sprint27.held_pairing
#print axioms XuGap.Sprint27.occupied_readings
