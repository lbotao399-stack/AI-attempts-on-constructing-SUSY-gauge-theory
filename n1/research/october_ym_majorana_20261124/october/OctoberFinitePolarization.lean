-- SPDX-License-Identifier: Apache-2.0
import OctoberFiniteWard

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.RG YM.Precision YM.Stationary YM.Wilson YM.Exterior YM.Bloch
open YM.Push.Uniform (firstClip wil initial_bounds)
open Function

/-- For opposite Fourier momenta and parallel color and link polarizations,
    reality and the symmetry of the Hessian make the entire coefficient real. -/
theorem opposite_wave_real {G : Gauge} {n : Side} (F : Link G n → ℝ)
    (regular : AnalyticAt ℝ F 0) (q : Site n) (i : G.ColorIndex) (v : TypeFace 1) :
    (noteAt F 2 (glyph ![-q,q] ![i,i] ![v,v])).im = 0 := by
  let waves := glyph (m:=n) ![-q,q] ![i,i] ![v,v]
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have flip : star waves = waves ∘ σ := by
    rw [show star waves = glyph (- ![-q,q]) ![i,i] ![v,v] from (glyph_flips ..).symm]
    funext j
    fin_cases j <;> simp [waves,σ,glyph]
  apply Complex.conj_eq_iff_im.mp
  exact (note_fixed F waves).trans (flip ▸ note_perm F regular waves σ)

/-- Exact covariance of the complete regulated Fourier Hessian of any matched
    top Wilson path under every unsigned permutation of lattice coordinates.
    At axial momentum the three transverse coordinate responses agree. -/
theorem wilson_wave_permutation {G : Gauge} {n : Side}
    (p : Clip) (R : PathData G)
    (peak : ∀ j ≤ 4, SameJet j (mainTerm p R ∘ (represent (n:=n))) (energy ∘ represent))
    (μ : ℝ) (hm : 0 < μ) (s : Signed) (unsigned : ∀ a, s.flip a = false)
    (q : Fin 2 → Site n) (b : Ink G 2) (v : Fin 2 → Axis) :
    let P := PoleTest (n:=n) p R μ
    noteAt P 2 (glyph q b (fun j => coord (s.perm (v j)))) =
      noteAt P 2 (glyph (fun j => s⁻¹.act (q j)) b (fun j => coord (v j))) := by
  intro P
  let W := PoleTest (n:=n) firstClip (wil G) μ
  have jets := determinant_jets_of_peak p R peak μ hm
  have matchH : noteAt P 2 = noteAt W 2 := by simp only [P,W,noteAt,beat,jets.jets 2 le_rfl]
  rw [matchH]
  have bounds := initial_bounds G (p:=firstClip) (μ:=1) (C:=1) (Λ:=0) zero_lt_one zero_le_one le_rfl rfl
  have invariant := pole_flip (n:=n) firstClip (wil G) μ bounds hm s unsigned
  have keep : noteAt (W ∘ orderTurn s) 2 = noteAt W 2 := by
    unfold noteAt beat
    rw [(invariant.iteratedFDeriv ℝ 2).eq_of_nhds]
  have eqn := priceNote W jets.right.analyticAt s q b v
  simpa only [keep,reflectFee,unsigned,Bool.false_eq_true,if_false,Finset.prod_const_one,one_mul] using eqn

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.opposite_wave_real
#print axioms OctoberRecovery.Stationary.wilson_wave_permutation
