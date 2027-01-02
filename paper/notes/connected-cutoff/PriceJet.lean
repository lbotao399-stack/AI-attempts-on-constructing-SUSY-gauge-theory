import YM.Extra.WILSON_STARTUP.Residual
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Left derivatives of a smooth function of a squared plaquette chord

We work with four independent links. The wrap-around case is recovered
by restricting directions to the four edges with their repetitions. -/
set_option maxHeartbeats 600000
namespace Paper.Occupied
open Function YM YM.WilsonStartup YM.WilsonStartup.Quad
open scoped ContDiff Matrix.Norms.Frobenius
attribute [local instance] Gauge.frobInner
noncomputable section

variable {G : Gauge} {f : ℝ → ℝ}

/-- Extend the squared chord off the group inside the matrix space. -/
def priceArgument (X : Quad.Space G) : ℝ :=
  ‖readMat X - 1‖ ^ 2 / G.colorScale ^ 2

theorem priceArgument_actual (U : Quad.Group G) :
    priceArgument (mat U) = G.chord (read U) ^ 2 := by
  rw [priceArgument,read_actual,← div_pow]
  rfl

theorem priceArgument_smooth (G : Gauge) :
    ContDiff ℝ ∞ (priceArgument (G:=G)) :=
  (((contDiff_norm_sq ℝ).comp (readMat_diff.sub contDiff_const)).div_const _).of_le le_top

def priceJet (f : ℝ → ℝ) : List (Quad.Dir G) → Quad.Space G → ℝ
  | [] => fun X => f (priceArgument X)
  | a :: l => fun X => _root_.deriv (fun s : ℝ => priceJet f l (spin (s • a) X)) 0

theorem priceJet_smooth (G : Gauge) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (fun z : (Fin k → Quad.Dir G) × Quad.Space G =>
      priceJet f (List.ofFn z.1) z.2) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero,priceJet]
    exact hf.comp ((priceArgument_smooth G).comp contDiff_snd)
  | succ k ih =>
    let E := (Fin (k+1) → Quad.Dir G) × Quad.Space G
    let path (z : E) (s : ℝ) :=
      priceJet f (List.ofFn (Fin.tail z.1)) (spin (s • z.1 0) z.2)
    have H : ContDiff ℝ ∞ (uncurry path) := by
      have ht : ContDiff ℝ ∞ (fun p : E × ℝ => Fin.tail p.1.1) :=
        contDiff_pi.mpr fun i => (contDiff_apply ..).comp contDiff_fst.fst
      have hd : ContDiff ℝ ∞ (fun p : E × ℝ => p.2 • p.1.1 0) :=
        contDiff_snd.smul ((contDiff_apply ..).comp contDiff_fst.fst)
      exact ih.comp (ht.prodMk ((spin_diff.of_le le_top).comp (hd.prodMk contDiff_fst.snd)))
    simp only [List.ofFn_succ,priceJet,_root_.deriv]
    exact (H.fderiv (g:=fun _ => (0:ℝ)) contDiff_const (m:=∞) le_rfl).clm_apply
      (g:=fun _ => (1:ℝ)) contDiff_const

theorem priceJet_scale (f : ℝ → ℝ) (k : ℕ) (a : Fin k → Quad.Dir G)
    (r : ℝ) (X : Quad.Space G) :
    priceJet f (List.ofFn (r • a)) X = r^k * priceJet f (List.ofFn a) X := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,priceJet,priceJet]
    change _root_.deriv (fun s : ℝ => priceJet f (List.ofFn (r • Fin.tail a))
      (spin (s • r • a 0) X)) 0 = _
    have hp (s : ℝ) : s • r • a 0 = (r*s) • a 0 := by rw [smul_smul,mul_comm]
    simp only [hp,ih,deriv_const_mul_field,deriv_comp_mul_left r
      (fun s => priceJet f (List.ofFn (Fin.tail a)) (spin (s • a 0) X)),mul_zero,smul_eq_mul]
    rw [pow_succ,mul_assoc]
    rfl

end
end Paper.Occupied
