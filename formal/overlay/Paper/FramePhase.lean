import YM.CF.Spire.Cash

/-! # Triviality of the frame logarithm for the real adjoint representation

The pair is constant. The logarithm is fixed by continuity on each
slow path and the cocycle at the common endpoint. This argument
uses the adjoint pairing and does not apply to chiral SU(5). -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.Fock
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open YM.CF.Dial YM.CF.Tulip YM.CF.Cube YM.CF.Spire YM.CF.Phase YM.CF.Brace
open MeasureTheory
section
variable {j : ℕ} {M : Male} {e p q : ℝ}
    {F : Bkg (More N) → Stun N → Stun N → ℂ}

/-- The color pairing is independent of the auxiliary frame in this representation. -/
theorem frame_independent (j : ℕ) (M : Male) (U : Bkg (More N)) (x y : Stun N) :
    coneP j M U x = coneP j M U y := rfl

theorem exp_one (f : Cane N j M e p F) (U : Bkg (More N)) (h : Guard U e)
    (x y : Stun N) (u : Slow U (hook x) p) (v : Slow U (hook y) p) :
    Complex.exp (F U x y) = 1 := by
  obtain ⟨a,b⟩ := f.rhythm U h x u y v
  apply smul_left_injective ℂ b
  exact a.trans ((frame_independent j M U y x).trans (one_smul ℂ _).symm)

/-- Equality of exponentials does not by itself determine a logarithm.
The diagonal value and continuity fix it along each slow path. -/
theorem log_on_path (f : Cane N j M e p F) (U : Bkg (More N)) (h : Guard U e)
    (x y : Stun N) (g : glideV U p x y) : F U x y = 0 := by
  obtain ⟨l,a,b,c,d⟩ := g
  have t : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have u : Slow U (hook x) p := b ▸ d 0 t
  have k : ContinuousOn (fun i => (U,x,l i)) (Set.Icc 0 1) :=
    continuousOn_const.prodMk (continuousOn_const.prodMk a)
  have z : ContinuousOn (fun i => F U x (l i)) (Set.Icc 0 1) :=
    f.cap.comp k (fun i hi => ⟨h,u,d i hi⟩)
  have s : F U x (l 0) = 0 := by
    rw [b]
    exact add_eq_left.mp (f.spore U h x u x u x u)
  rw [← c]
  exact carry_log isPreconnected_Icc z (continuousOn_const (c:=(0:ℂ))) 0 t
    (fun i hi => (exp_one f U h x (l i) u (d i hi)).trans Complex.exp_zero.symm)
    s 1 ⟨zero_le_one,le_rfl⟩

theorem log_zero (f : Cane N j M e p F) (U : Bkg (More N)) (h : Guard U e)
    (w : truckV N q p e) (b : q ≤ p)
    (x y : Stun N) (u : Slow U (hook x) q) (v : Slow U (hook y) q) :
    F U x y = 0 := by
  obtain ⟨z,r,t⟩ := w U h x u y v
  have a := log_on_path f U h x z r
  have k := log_on_path f U h y z t
  obtain ⟨l,_,_,c,d⟩ := r
  have m : Slow U (hook z) p := c ▸ d 1 ⟨zero_le_one,le_rfl⟩
  have s := f.spore U h x (fun i j => (u i j).trans_le b) y
    (fun i j => (v i j).trans_le b) z m
  rwa [a,k,add_zero] at s

end

variable {j : ℕ} {M : Male} {e p q r : ℝ} {m B : ℕ+} {F : Duet m B}

/-- Only frames in the support of the averaging law enter the integral. -/
theorem song_zero (f : Cane (CSide m B) j M e p F)
    (a : Cube.enoughV B e r) (he : 0 ≤ e) (b : r ≤ q) (c : q ≤ p)
    (w : truckV (CSide m B) q p e) (U : Skin m B) (h : Guard U e)
    (x : Sheen m B) (u : Slow U (hook x) q) :
    song m B F U x = 0 := by
  have z : herald m B F U x = fun _ => 0 := by
    funext y
    unfold herald
    by_cases t : law m B U y = 0
    · simp [t]
    have v := starK a he h (law_rich m B U y t)
    have k : Slow U (hook (starfish m B U y)) q := fun i l => (v i l).trans_le b
    rw [log_zero f U h w c _ _ k u,mul_zero]
  rw [song,z,integral_zero]

theorem chant_eq (f : Cane (CSide m B) j M e p F)
    (a : Cube.enoughV B e r) (he : 0 ≤ e) (b : r ≤ q) (c : q ≤ p)
    (w : truckV (CSide m B) q p e) (U : Skin m B) (h : Guard U e)
    (x : Sheen m B) :
    chant m B j M F U = sized (coneP j M U x) := by
  let y := starfish m B U (cue_from U).choose
  have v := starK a he h (cue_from U).choose_spec
  have k : Slow U (hook y) q := fun i l => (v i l).trans_le b
  have z := song_zero f a he b c w U h y k
  change sized (Complex.exp (-song m B F U y) • coneP j M U y) = _
  rw [z,neg_zero,Complex.exp_zero,one_smul,frame_independent j M U y x]
end
end Paper.Occupied
