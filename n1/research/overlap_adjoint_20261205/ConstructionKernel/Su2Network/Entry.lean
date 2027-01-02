import Su2Network.Walk

/-! An absolute word expansion for a matrix entry. Summation may combine infinitely many series with unrelated index sets. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {d : Window} {x y z : Site n} {b c : ℝ} {F G : Chart n → ℂ}

/-- An absolutely convergent decomposition, before collecting coincident or permuted monomials. -/
def Expands (d : Window) (x y : Site n) (F : Chart n → ℂ) (b : ℝ) : Prop :=
  ∃ (I : Type) (w : I → List (Label n)) (a : I → ℂ),
    Summable (fun i => price d x y (w i) (a i)) ∧
    (∑' i, price d x y (w i) (a i)) ≤ b ∧
    ∀ u, Inside d.radius u → HasSum (fun i => a i * monomial (w i) u) (F u)

theorem Expands.nonneg (h : Expands d x y F b) : 0 ≤ b := by
  obtain ⟨I,w,a,_,h,_⟩ := h
  exact (tsum_nonneg fun _ => price_nonneg _ _ _ _ _).trans h

theorem Expands.mono (h : Expands d x y F b) (h' : b ≤ c) : Expands d x y F c := by
  obtain ⟨I,w,a,hs,h,hu⟩ := h
  exact ⟨I,w,a,hs,h.trans h',hu⟩

theorem Expands.congr (h : Expands d x y F b)
    (h' : ∀ u, Inside d.radius u → F u = G u) : Expands d x y G b := by
  obtain ⟨I,w,a,hs,h,hu⟩ := h
  exact ⟨I,w,a,hs,h,fun u hh => (h' u hh) ▸ hu u hh⟩

theorem single (d : Window) (x y : Site n) (w : List (Label n)) (a : ℂ) :
    Expands d x y (fun u => a * monomial w u) (price d x y w a) := by
  refine ⟨Unit,fun _ => w,fun _ => a,(hasSum_fintype _).summable,(hasSum_unique _).tsum_eq.le,?_⟩
  exact fun _ _ => hasSum_unique _

theorem constant (d : Window) (x y : Site n) (a : ℂ) :
    Expands d x y (fun _ => a) (‖a‖ * Real.exp (d.rate * length x y)) := by
  simpa [monomial,price,walk] using single d x y [] a

theorem located [NeZero n] (d : Window) (x : Site n) (a : ℂ) :
    Expands d x x (fun _ => a) ‖a‖ := by simpa using constant d x x a

theorem vanish (d : Window) (x y : Site n) :
    Expands d x y (fun _ => 0) 0 := by simpa using constant d x y 0

theorem Expands.sum {J : Type} {F : J → Chart n → ℂ} {b : J → ℝ}
    (h : ∀ j, Expands d x y (F j) (b j)) (hb : Summable b)
    (hf : ∀ u, Inside d.radius u → HasSum (fun j => F j u) (G u)) :
    Expands d x y G (∑' j, b j) := by
  choose I w a hs hk hu using h
  let p := fun j i => price d x y (w j i) (a j i)
  have hp (j : J) : 0 ≤ ∑' i, p j i := tsum_nonneg (fun i => price_nonneg _ _ _ _ _)
  have ht := Summable.of_nonneg_of_le hp hk hb
  have hh : Summable (fun t : Σ j, I j => p t.1 t.2) :=
    (summable_sigma_of_nonneg (fun i => price_nonneg _ _ _ _ _)).mpr ⟨hs,ht⟩
  refine ⟨Σ j, I j,fun i => w i.1 i.2,fun i => a i.1 i.2,hh,
    hh.tsum_sigma.le.trans (ht.tsum_le_tsum hk hb),?_⟩
  intro u h₀
  apply (hf u h₀).sigma_of_hasSum (fun j => hu j u h₀)
  exact Summable.of_norm_bounded _ hh fun _ => price_eval _ _ _ _ _ h₀

theorem Expands.finite {J : Type} [Fintype J] {F : J → Chart n → ℂ} {b : J → ℝ}
    (h : ∀ j, Expands d x y (F j) (b j)) :
    Expands d x y (fun u => ∑ j, F j u) (∑ j, b j) := by
  rw [← tsum_fintype]
  exact Expands.sum h ((hasSum_fintype _).summable) fun _ _ => hasSum_fintype _

theorem Expands.add (h : Expands d x y F b) (k : Expands d x y G c) :
    Expands d x y (fun u => F u + G u) (b+c) := by
  have hh : ∀ j : Bool, Expands d x y (if j then F else G) (if j then b else c) := by
    intro j
    cases j <;> assumption
  simpa only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true] using Expands.finite hh

theorem Expands.scale (h : Expands d x y F b) (s : ℂ) :
    Expands d x y (fun u => s * F u) (‖s‖ * b) := by
  obtain ⟨I,w,a,hs,h,hu⟩ := h
  refine ⟨I,w,fun i => s*a i,?_,?_,?_⟩
  · simpa only [price,norm_mul,mul_assoc] using hs.mul_left ‖s‖
  · simp only [price,norm_mul,mul_assoc,tsum_mul_left]
    simpa only [price,mul_assoc] using mul_le_mul_of_nonneg_left h (norm_nonneg s)
  intro u hz
  simpa only [mul_assoc] using (hu u hz).mul_left s

end XuGap.Su2Construction.Network
end
