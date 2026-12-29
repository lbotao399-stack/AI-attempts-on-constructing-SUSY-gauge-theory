import XuGap.WardGaussian
import XuGap.CenteredEquation

/-!
# First variation on the entire exterior algebra

Only the matrix along the curve is differentiated. A moving test word
can be expanded in a fixed basis with differentiable coefficients.
-/

noncomputable section
open Filter Finset
open scoped Matrix BigOperators Topology
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {n : ℕ} [NeZero n]

def differential (A B : Op n) : Ket (Slot n) where
  toFun := (gaussianLaw n).variation A B
  map_add' x y := by
    simp only [PairLaw.variation,gaussianLaw,addPair,add_mul,map_add,mul_add,sum_add_distrib,
      add_div]
  map_smul' c x := by
    simp only [PairLaw.variation,gaussianLaw,addPair,Algebra.smul_mul_assoc,map_smul,
      RingHom.id_apply,smul_eq_mul,← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem gaussian_derivative {z : ℝ} {A : ℝ → Op n} {B : Op n}
    (ha : ∀ᶠ t in 𝓝 z, Skew (orderedMatrix (A t)))
    (hd : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) z) (x : Bra (Slot n)) :
    HasDerivAt (fun t => gaussian (A t) x) (differential (A z) B x) z := by
  suffices hx : ∀ l : List (Test (Slot n)),
      HasDerivAt (fun t => gaussian (A t) (x * (l.map gen).prod))
        (differential (A z) B (x * (l.map gen).prod)) z by
    simpa only [List.map_nil,List.prod_nil,mul_one] using hx []
  induction x using CliffordAlgebra.right_induction with
  | algebraMap c =>
    intro l
    have hb : (gaussianLaw n).homogeneous l.length (l.map gen).prod := by
      refine ⟨l.get,?_⟩
      have he (k : ℕ) (f : Fin k → Test (Slot n)) : (List.map gen (List.ofFn f)).prod = blade f := by
        rw [List.map_ofFn,blade,ExteriorAlgebra.ιMulti_apply]
        rfl
      exact (by simpa only [List.ofFn_get] using he l.length l.get)
    have e : HasDerivAt (fun t => gaussian (A t) (l.map gen).prod)
        (differential (A z) B (l.map gen).prod) z :=
      (gaussianLaw n).derivative (c := A) (B := B) ha (fun p => hd p.1 p.2) hb
    simp only [Algebra.algebraMap_eq_smul_one,Algebra.smul_mul_assoc,one_mul,map_smul,
      smul_eq_mul]
    exact e.const_mul c
  | add a b ih jh =>
    intro l
    simp only [add_mul,map_add]
    exact (ih l).add (jh l)
  | mul_ι u a ih =>
    intro l
    simpa only [List.map_cons,List.prod_cons,gen,mul_assoc] using ih (u :: l)

theorem sea_derivative {z : ℝ} {U : ℝ → Config n} {B : Op n} {β : ℝ} (m : ℝ → ℝ)
    (ha : ∀ᶠ t in 𝓝 z, gaugeDensity β (U t) ≠ 0)
    (hd : ∀ i j, HasDerivAt (fun t => majoranaMatrix (U t) (m t) i j) (B i j) z)
    (x : Bra (Slot n)) :
    HasDerivAt (fun t => fieldKet (U t) (m t) x)
      (differential (majoranaMatrix (U z) (m z)) B x) z :=
  gaussian_derivative (A := fun t => majoranaMatrix (U t) (m t))
    (ha.mono fun t h => skew_majorana β (U t) (m t) h) hd x

theorem original_derivative {z : ℝ} {U : ℝ → Config n} {B : Op n} {β : ℝ}
    (ha : ∀ᶠ t in 𝓝 z, gaugeDensity β (U t) ≠ 0)
    (hd : ∀ i j, HasDerivAt (fun t => majoranaMatrix (U t) masslessTuning i j) (B i j) z)
    (x : Bra (Slot n)) :
    HasDerivAt (fun t => original (U t) x)
      (differential (majoranaMatrix (U z) masslessTuning) B x) z :=
  gaussian_derivative (A := fun t => majoranaMatrix (U t) masslessTuning)
    (ha.mono fun t h => skew_majorana β (U t) masslessTuning h) hd x

#print axioms XuGap.Measured.differential
#print axioms XuGap.Measured.gaussian_derivative
#print axioms XuGap.Measured.sea_derivative
#print axioms XuGap.Measured.original_derivative

end XuGap.Measured
