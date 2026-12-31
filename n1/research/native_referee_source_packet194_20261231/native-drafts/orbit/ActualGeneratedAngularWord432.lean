import ActualGlobalAngularWard432
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Native finite generated-word portion of the original exterior
angular source. Uses literal target shell labels and compact
derivative profiles, and a single vacuum read on actual words.
There are exactly eight shell occurrences. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Matrix Paper Complex MeasureTheory
open scoped Topology ContDiff BigOperators SchwartzMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev ShellIndex := Fin 4 × Bool

/-- The literal moment-times-derivative profile of the compact
enclosing test, converted to the actual target Schwartz carrier. -/
def actualAngularProfile (f : Space → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ρ μ : Fin 4) : Test := by
  let a : Space := EuclideanSpace.single μ 1
  let d : Space → ℝ := fun p => fderiv ℝ f p a
  have hd : ContDiff ℝ ∞ d :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hdc : HasCompactSupport d := hc.fderiv_apply ℝ a
  have hcc : HasCompactSupport (fun p => (d p : ℂ)) := by
    rw [hasCompactSupport_iff_eventuallyEq] at hdc ⊢
    filter_upwards [hdc] with p hp
    simp [hp]
  exact (hcc.mul_left (f := fun p => coord ρ p)).toSchwartzMap
    ((coord ρ).contDiff.mul (Complex.ofRealCLM.contDiff.comp hd))

/-- The literal eight shell rows. Bool true has moment rho and
tensor column sigma; false exchanges rho and sigma. -/
def actualAngularEntry (T : Fin 4 → Fin 4 → V) (ρ σ : Fin 4)
    (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (j : ShellIndex) : V × Test :=
  if j.2 then (T j.1 σ,actualAngularProfile f hf hc ρ j.1)
  else (T j.1 ρ,actualAngularProfile f hf hc σ j.1)

/-- Outward charge is negative gradient density; exact signs are
minus for rho*sigma row and plus for the exchanged row. -/
def angularSign (j : ShellIndex) : ℂ := if j.2 then -1 else 1

theorem angularSign_norm (j : ShellIndex) : ‖angularSign j‖ = 1 := by
  simp only [angularSign]
  split <;> simp

def actualShellValue (G : Points V) (T : Fin 4 → Fin 4 → V) (ρ σ : Fin 4)
    (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (w : Word V) : ℂ :=
  ∑ j : ShellIndex, angularSign j *
    value G (actualAngularEntry T ρ σ f hf hc j :: w)

def LowWord (low : V → Prop) (w : Word V) : Prop :=
  ∀ e ∈ w, low e.1

/-- Actual finite source receiver: generation of a field beside all
eight fixed exterior shell rows and the untouched finite word.
The physical norm is the one selected reflection Hilbert norm;
the vacuum read and actual word value are not independently fitted.
The source occurrence can be replaced in its original place. -/
theorem actualGeneratedShellZero
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (G : Points V) (T : Fin 4 → Fin 4 → V) (ρ σ : Fin 4)
    (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (low : V → Prop) (ok : Word V → Prop) (vec : Word V → H) (vac : H →L[ℂ] ℂ)
    (hv : ‖vac‖ ≤ 1)
    (hval : ∀ w, ok w → ∀ j : ShellIndex,
      vac (vec (actualAngularEntry T ρ σ f hf hc j :: w)) =
        value G (actualAngularEntry T ρ σ f hf hc j :: w))
    (hold : ∀ w, LowWord low w → ok w → actualShellValue G T ρ σ f hf hc w = 0)
    (gen : ∀ (p : Word V) (e : V × Test) (w : Word V),
      LowWord low p → ok (p ++ e :: w) → ∀ ε > 0,
      ∃ (m : ℕ) (c : Fin m → ℂ) (a : Fin m → Word V),
        (∀ i, LowWord low (a i) ∧ ok (p ++ a i ++ w)) ∧
        ∀ j : ShellIndex,
          ‖vec (actualAngularEntry T ρ σ f hf hc j :: (p ++ e :: w)) -
             ∑ i, c i • vec (actualAngularEntry T ρ σ f hf hc j ::
               (p ++ a i ++ w))‖ ≤ ε) :
    ∀ w, ok w → actualShellValue G T ρ σ f hf hc w = 0 := by
  let E (j : ShellIndex) := actualAngularEntry T ρ σ f hf hc j
  let F (w : Word V) := actualShellValue G T ρ σ f hf hc w
  have step (w : Word V) : ∀ p : Word V, LowWord low p →
      ok (p++w) → F (p++w)=0 := by
    induction w with
    | nil =>
      intro p hp hok
      simpa [F] using (hold p hp (by simpa using hok))
    | cons e w ih =>
      intro p hp hok
      by_contra hne
      let ε : ℝ := ‖F (p ++ e :: w)‖ / 16
      have he : 0 < ε := div_pos (norm_pos_iff.mpr hne) (by norm_num)
      obtain ⟨m,c,a,ha,hg⟩ := gen p e w hp hok ε he
      have hzero (i : Fin m) : F ((p ++ a i) ++ w) = 0 := by
        apply ih
        · intro z hz
          rw [List.mem_append] at hz
          exact hz.elim (hp z) ((ha i).1 z)
        · simpa only [List.append_assoc] using (ha i).2
      have hpair (j : ShellIndex) :
          ‖value G (E j :: (p ++ e :: w)) -
            ∑ i, c i * value G (E j :: (p ++ a i ++ w))‖ ≤ ε := by
        let d := vec (E j :: (p ++ e :: w)) -
          ∑ i, c i • vec (E j :: (p ++ a i ++ w))
        have hd : ‖d‖ ≤ ε := hg j
        have hh := vac.le_opNorm d
        have hbound : ‖vac d‖ ≤ ε := calc
          _ ≤ ‖vac‖ * ‖d‖ := hh
          _ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
          _ ≤ ε := by simpa using hd
        have hv0 := hval (p ++ e :: w) hok j
        have hv1 (i : Fin m) := hval (p ++ a i ++ w) (ha i).2 j
        simpa only [d,map_sub,map_sum,map_smul,smul_eq_mul,E,hv0,hv1] using hbound
      have hh : F (p ++ e :: w) =
          ∑ j : ShellIndex, angularSign j *
            (value G (E j :: (p ++ e :: w)) -
            ∑ i, c i * value G (E j :: (p ++ a i ++ w))) := by
        have hsum : (∑ i, c i * F ((p ++ a i) ++ w))=0 :=
          Finset.sum_eq_zero fun i _ => by rw [hzero i,mul_zero]
        unfold F at hsum ⊢
        unfold actualShellValue at hsum ⊢
        change (∑ j, angularSign j * value G (E j :: (p ++ e :: w))) = _
        simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
        have hre : (∑ j : ShellIndex, ∑ i : Fin m,
            angularSign j * (c i * value G (E j :: (p ++ a i ++ w)))) = 0 := by
          rw [Finset.sum_comm]
          calc
            _ = ∑ i : Fin m, c i * ∑ j : ShellIndex,
                angularSign j * value G (E j :: (p ++ a i ++ w)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
            _ = 0 := by simpa only [List.append_assoc,E] using hsum
        rw [hre,sub_zero]
      have hn : ‖F (p ++ e :: w)‖ ≤ 8*ε := by
        rw [hh]
        calc
          _ ≤ ∑ j : ShellIndex, ‖angularSign j *
              (value G (E j :: (p ++ e :: w)) -
              ∑ i, c i * value G (E j :: (p ++ a i ++ w)))‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _j : ShellIndex, ε := by
            apply Finset.sum_le_sum
            intro j _
            rw [norm_mul,angularSign_norm,one_mul]
            exact hpair j
          _ = 8*ε := by simp [ShellIndex,Fintype.card_prod]
      change ‖F (p ++ e :: w)‖ ≤ 8*(‖F (p ++ e :: w)‖/16) at hn
      linarith [norm_pos_iff.mpr hne]
  intro w hw
  simpa [F] using step w [] (by simp [LowWord]) (by simpa using hw)

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualGeneratedShellZero
