-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonGerms

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Bloch YM.Lattice YM.Wilson YM.RG YM.Precision YM.Exterior YM.Stationary
open YM.WilsonStartup.Design YM.Push.Uniform

/-- One set of bare Wilson vertices gives the exact vector and ghost loop
    sums at every finite side and positive regulator for every path satisfying
    the October top-scale jet condition. The two external modes are arbitrary. -/
theorem finite_wilson_loop_sum (G : Gauge) :
    ∃ (σ M : ℝ) (H : Jar G), 0 < σ ∧ 0 ≤ M ∧ H.fees σ M ∧ H.grey ∧
      ∀ (n : Side) (p : Clip) (R : PathData G),
        (∀ j ≤ 4, SameJet j (mainTerm p R ∘ (represent (n:=n))) (Wilson.energy ∘ represent)) →
      ∀ μ : ℝ, 0 < μ → ∀ (i j : Loc G 1) (k l : Site n),
        beat (PoleTest (n:=n) p R μ) 0 2 ![relay k i,relay l j] =
          if k+l=0 then
            ∑ q : Site n, (((1/2:ℝ):ℂ) * (massif G μ H.cast).figure i j (mon l) (mon q) -
                (coring G μ).figure i j (mon l) (mon q))
          else 0 := by
  obtain ⟨σ,M,hσ,hM,H,fees,wilson⟩ := vintageWilson G
  refine ⟨σ,M,H,hσ,hM,fees,wilson,fun n p R jet μ hμ i j k l => ?_⟩
  obtain ⟨A,_,b⟩ := bound_arbitrary firstClip G (by rfl) 1 zero_lt_one
  have hp := b A le_rfl 0 le_rfl
  have initial : intended firstClip (top G firstClip) (m:=n) = WilsonQ G n := by
    funext x
    rw [intended,WilsonQ,main_top firstClip _ (by rfl)]
    simp [diff,bulk,firstClip]
  have ticket := Jar.cast_book fees n (initial ▸ wilson n) hp
  have awards := gemF ticket hp (level firstClip (by rfl) n (le_refl 1) (le_refl 1))
    (attached firstClip) (top_sworn firstClip (by rfl)) hμ
  have hs := (startup_determinant_jets (G:=G) (n:=n) firstClip (by rfl) μ hμ).jets 2 le_rfl
  have ht := (determinant_jets_of_peak p R jet μ hμ).jets 2 le_rfl
  rw [(awards.carry (ht.trans hs.symm)) i j k l]
  split
  · simp only [shop,amena,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_inv_cancel_left₀ (by exact_mod_cast (cents_pos (m:=n)).ne')]
  · rfl

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.finite_wilson_loop_sum
