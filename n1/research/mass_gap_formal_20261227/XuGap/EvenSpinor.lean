import XuGap.SpinorScale
import XuGap.FieldShell

/-!
# The even shell estimates from the two physical odd variations

The derivative and both odd actions use exactly the same energy
parameter. This includes the varying cutoff after dilation.
-/
noncomputable section
open Real
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {j K : ℝ} {v : Momentum}
    (a : EnergySpinPair P Ω)
    {A : ℝ → Momentum → H →L[ℂ] H}
    (reg : ∀ E, 0 < E → E ≤ 1 → RegularBand (A E))
    (der : ∀ E, 0 < E → E ≤ 1 → ∀ x,
      HasLineDerivAt ℝ (A E) (translationAction (a.l E) (A E x)) x v)
    (q : OddShellFamily P Ω (j+1/2) K (fun E x => bandAct (a.q E) false (A E x)))
    (b : OddShellFamily P Ω (j+1/2) K (fun E x => bandAct (a.b E) false (A E x)))

def EnergySpinPair.evenFamily : EvenShellFamily P Ω j K v A where
  regular := reg
  frame E he hu :=
    ⟨a.q E,a.b E,a.l E,a.mixed E he,(a.bound E he).1,(a.bound E he).2,der E he hu,
      q.frame E he hu,b.frame E he hu⟩
  interior := ⟨a.q,a.b,a.l,a.mixed,a.bound,a.zero,a.preserve,der,q.interior,b.interior⟩

include reg der q b in
theorem EnergySpinPair.shell {χ : CompactTransfer} {R : ℝ} (p : TransferPatch χ v R)
    (S : ℝ) :
    ShellEstimate P Ω S (j+1) (1/2) (fun E s => shellRead χ.test (s*E) (A E)) :=
  (a.evenFamily reg der q b).shell p S

omit [CompleteSpace H] in
theorem regular_rescale {E : ℝ} (h : RegularBand (A E)) (r : ℝ) :
    RegularBand (fun x : Momentum => A E (r • x)) := by
  obtain ⟨M,hM⟩ := h.bdd
  exact ⟨h.cont.comp (continuous_const.smul continuous_id),M,fun _ => hM _⟩

#print axioms XuGap.EnergySpinPair.shell
#print axioms XuGap.regular_rescale
end XuGap
