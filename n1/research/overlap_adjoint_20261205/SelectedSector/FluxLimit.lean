import SelectedSector.ExtractPair
import XuGap.NativeOriginalB7RotationShell947

/-! Use the ordinary limit of the measured moment. After quotienting
by literal integration by parts, restrict one fixed linear finite part
to every shell. The resulting probes are constant in the auxiliary
index. The original radius-dependent data remain in the identity
below, including the exact site and ordering. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

open NativeOriginalB7ShellQuotient947
variable {V T I : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T]
variable (R : RotationFields V) (F : RotationTests T)
variable (L : ℕ → T →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] I → ℂ)
    (ibp : ∀ n b i h v, L n h (shellFieldDeriv R b i v) =
      -L n (shellTestDeriv F b i h) v)

variable (sign rotation : Module.End ℂ V)
    (hqCommute : ∀ b i v, R.q (shellFieldDeriv R b i v) = shellFieldDeriv R b i (R.q v))
    (hsCommute : ∀ b i v, sign (shellFieldDeriv R b i v) = shellFieldDeriv R b i (sign v))
    (eval : V →ₗ[ℂ] I → ℂ) (separates : Function.Injective eval) (move : I → I)
    (c : ℂ) (hc : c ≠ 0)


variable (point : ∀ Y i, eval (R.q Y) i = eval Y (move i))
    (ward : ∀ h v O i, ∀ᶠ n in atTop,
      L n h (R.q v) O i + L n h (sign v) (R.q O) i = L n h v O (move i))
    (flux : ∀ O i, Tendsto (fun n =>
      rawFluxRow R F L n O i 0 + rawFluxRow R F L n O i 1) atTop (𝓝 (eval (c • rotation O) i)))
    (fit : ∀ h v O, ∃ (E : Submodule ℂ V) (_ : FiniteDimensional ℂ E) (Y : ℕ → E),
      ∀ i, Tendsto (fun n => L n h v O i - eval (Y n) i) atTop (𝓝 0))
    (D : Extraction)

def extractedShell : RotationShell R F (shellPhi R F) I where
  qShell := shellEnd R F R.q hqCommute
  sign := shellEnd R F sign hsCommute
  rotation := rotation
  c := c
  hc := hc
  hq h v := (shellEnd_phi R F R.q hqCommute h v).symm
  hp i h v := shellPhi_ibp R F false i h v
  hd i h v := shellPhi_ibp R F true i h v
  eval := eval
  separates := separates
  probe _ := D.pair (fun n => shellReading R F (L n) (ibp n))
  move := move
  pointWard := point
  shellWard x O i := Eventually.of_forall (fun _ => D.pair_ward _
    (shellWard_of_pure R F R.q sign hqCommute hsCommute L ibp move ward x O i))
  rotationWard O i := by
    refine Eventually.of_forall fun _ => D.ordinary ?_
    simpa only [rawFlux_exact R F L ibp] using flux O i
  wilson x O := by
    obtain ⟨E,hE,Y,e⟩ := shellWilson_of_pure R F L ibp eval fit x O
    letI : FiniteDimensional ℂ E := hE
    obtain ⟨y,hy⟩ := D.pair_fit (fun n => shellReading R F (L n) (ibp n)) eval x O E Y e
    refine ⟨E,hE,fun _ => y,fun i => ?_⟩
    simp only [hy,sub_self]
    exact tendsto_const_nhds

theorem extractedShell_read (n : ℕ) (h : T) (v O : V) (i : I) :
    (extractedShell R F L ibp sign rotation hqCommute hsCommute eval separates
      move c hc point ward flux fit D).probe n (shellPhi R F h v) O i =
    D.eval (fun j => L j h v O i) := by
  change D.eval (fun j => shellReading R F (L j) (ibp j) (shellPhi R F h v) O i) = _
  simp only [shellReading_phi]

#print axioms XuGap.SelectedSector.extractedShell
#print axioms XuGap.SelectedSector.extractedShell_read
end XuGap.SelectedSector
