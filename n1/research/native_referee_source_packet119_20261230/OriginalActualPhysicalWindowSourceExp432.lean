import OriginalActualPhysicalWindowExponentialBind432
import OriginalActualMixedPhysicalRowsColumns432
import Mathlib.Tactic
/-! Actual (10.21) source binding: A and D are literally generated from
one full selected affine row, not independent matrix entries. The shell
is the native physical-coordinate roster, not the size of the lattice. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalWindowSourceExp432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 ActualPrincipalPathPower851 ActualNativeInverseShell851
 OriginalActualPhysicalGramJet432 OriginalActualPhysicalWindowJet432
 OriginalActualPhysicalWindowExponentialJet432 OriginalActualPhysicalWindowExponentialBind432
variable {G I R:Type} [Fintype G] [DecidableEq G] [Fintype R]
theorem actual_selected_inverse_exponential_source
    {n:ℕ}[NeZero n]
    (w:Windows I G)(F F':Rows G R)(O:NativeWindowRoster G)
    (u:ℝ)(i:G)(d:G→G→ℝ)(o:G)(P:ℕ)(ρ B K L b:ℝ)
    (anchor:G→ActualNativeFaceSelectorBall851.Site n)(orient:G→Fin 4×Fin 4)
    (hinj:Function.Injective (fun p:G=>(anchor p,orient p)))
    (hmetric:∀x y,(ActualNativeFaceSelectorBall851.nativeSupDist (anchor x) (anchor y):ℝ)≤L*d x y+b)
    (hρ:0<ρ)(hL:0<L)(hB:0≤B)(hK:0≤K)
    (hd:∀x y,0≤d x y)(htri:∀x y z,d x z≤d x y+d y z)
    (hD:∀x,∑y:G,weightAbs d (4*ρ) (fullGramJet w F F') x y≤K*(1+d o x)^P)
    (hA:∀j k:O.patch i, |(actualLocalGram (fullSelectedGram w F) O u i)⁻¹ j k|≤B*Real.exp (-4*ρ*d j.val k.val))
    (x y:O.patch i):
    |actualLocalJet (fullSelectedGram w F) (fullGramJet w F F') O u i x y|≤
      (1+d o x.val)^P*(B*K*B*((P.factorial:ℝ)/ρ^P*Real.exp ρ)*
         (Real.exp ((2*ρ)*b/L)*nativeShellConstant ((2*ρ)/L))*
         (Real.exp ((2*ρ)*b/L)*nativeShellConstant ((2*ρ)/L)))*Real.exp (-ρ*d x.val y.val):=by
  let τ:=fun x:G=>(1+d o x)^P
  let T:=((P.factorial:ℝ)/ρ^P*Real.exp ρ)
  let S:=Real.exp ((2*ρ)*b/L)*nativeShellConstant ((2*ρ)/L)
  have ht:∀x,0≤τ x:=fun x=>pow_nonneg (by linarith [hd o x]) _
  have hs:∀x,∑y:G,Real.exp (-(2*ρ)*d x y)≤S:=
    fun x=>actualNativeMetricShell anchor orient hinj d (2*ρ) L b (by positivity) hL hmetric x
  have hS:0≤S:=(Finset.sum_nonneg (fun y _=>Real.exp_nonneg _)).trans (hs o)
  exact actual_inverse_jet_exp_entry (fullSelectedGram w F) (fullGramJet w F F') O u i d τ ρ B K T S
    hρ.le hB hK (by dsimp [T]; positivity) hS ht hd htri
    (actual_tau_exp d o ρ P hρ hd (fun x y=>htri o x y)) hA
    (by simpa only [neg_mul] using actual_weightRow_to_entry (fullGramJet w F F') d τ (4*ρ) K hD)
    (fun x=>by simpa only [neg_mul] using actual_patch_shell O d (2*ρ) S hs i x)
    x y

end XuGap.OriginalActualPhysicalWindowSourceExp432
#print axioms XuGap.OriginalActualPhysicalWindowSourceExp432.actual_selected_inverse_exponential_source
