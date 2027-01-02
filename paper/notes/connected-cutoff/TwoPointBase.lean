import InvariantExtend
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Normal and tangential coordinates at the two-point collision -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 18000
namespace Paper.Occupied.TwoPoint
open Filter LineDeriv
open scoped Topology ContDiff SchwartzMap
noncomputable section

abbrev Sites := Fin 2 → Space

def diff : Sites →L[ℝ] Space :=
  (ContinuousLinearMap.proj 0 : Sites →L[ℝ] Space) - ContinuousLinearMap.proj 1

def base : Sites →L[ℝ] Space := ContinuousLinearMap.proj 1

def diag : Space →L[ℝ] Sites :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ Space

def tangent : Sites →L[ℝ] Sites := diag ∘L base

def coord (i : Fin 4) : Sites →L[ℝ] ℝ := (EuclideanSpace.proj i) ∘L diff

def normal (i : Fin 4) : Sites := Pi.single 0 (EuclideanSpace.single i 1)

theorem split_normal (v : Sites) :
    ∑ i : Fin 4, coord i v • normal i = v - tangent v := by
  funext j
  rw [Finset.sum_apply]
  fin_cases j
  · change (∑ i, (coord i v • normal i) 0) = v 0 - v 1
    simp only [normal,Pi.smul_apply,Pi.single_eq_same]
    simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using!
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (v 0-v 1)
  · change (∑ i, (coord i v • normal i) 1) = v 1 - v 1
    simp [normal]

def trace : 𝓢(Sites,ℂ) →L[ℂ] 𝓢(Space,ℂ) :=
  SchwartzMap.compCLM ℂ diag.hasTemperateGrowth ⟨1,1,fun x => by
    rw [pow_one,one_mul]
    exact le_trans (show ‖x‖ ≤ ‖diag x‖ from norm_le_pi_norm (diag x) 0)
      (le_add_of_nonneg_left zero_le_one)⟩

theorem trace_apply (f : 𝓢(Sites,ℂ)) (z : Space) : trace f z = f (diag z) := rfl

def cutoff : ContDiffBump (0:Space) := ⟨1,2,zero_lt_one,one_lt_two⟩

private theorem cutoff_bound (B : Space → ℝ) (h : ContDiff ℝ ∞ B)
    (hB : HasCompactSupport B) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖iteratedFDeriv ℝ j (B ∘ diff) x‖ ≤ A := by
  let f := hB.toSchwartzMap h
  obtain ⟨C,hC,hj⟩ := f.decay 0 j
  refine ⟨C*‖diff‖^j,by positivity,fun x => ?_⟩
  rw [diff.iteratedFDeriv_comp_right h _ (i:=j) (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_zero,one_mul] using! hj (diff x))
    (by positivity)

private theorem strip_bound {x : Sites} (h : x ∈ tsupport (⇑cutoff ∘ diff)) :
    ‖x‖ ≤ 2*(1+‖base x‖) := by
  have hb : tsupport (⇑cutoff ∘ diff) ⊆ {y | ‖diff y‖ ≤ 2} := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le diff.continuous.norm continuous_const)
    change ‖diff y‖ ≤ 2
    by_contra! hn
    exact hy (cutoff.zero_of_le_dist (by rw [dist_zero_right]; exact hn.le))
  have hd : ‖x 0 - x 1‖ ≤ 2 := hb h
  change ‖x‖ ≤ 2*(1+‖x 1‖)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · change ‖x 0‖ ≤ _
    linarith [norm_le_norm_sub_add (x 0) (x 1),norm_nonneg (x 1)]
  · change ‖x 1‖ ≤ _
    linarith [norm_nonneg (x 1)]

theorem lift_bound (B : Space → ℝ) (hdB : ContDiff ℝ ∞ B)
    (hB : HasCompactSupport B) (hz : ∀ z, cutoff z = 0 → B z = 0) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : 𝓢(Space,ℂ)) (x : Sites),
      ‖x‖^k * ‖iteratedFDeriv ℝ j (fun y => B (diff y) • g (base y)) x‖ ≤
        C * jetSize k j g := by
  choose A hA h using cutoff_bound B hdB hB
  let c (i : ℕ) := (j.choose i : ℝ) * A i * ‖base‖^(j-i) * 2^k * 2^k
  have hc (i : ℕ) : 0 ≤ c i := by unfold c; have := hA i; positivity
  refine ⟨∑ i ∈ Finset.range (j+1), c i,Finset.sum_nonneg fun i _ => hc i,fun g x => ?_⟩
  have hg : 0 ≤ jetSize k j g := apply_nonneg _ _
  have hs : ContDiff ℝ ∞ (B ∘ diff) := hdB.comp diff.contDiff
  have ht : ContDiff ℝ ∞ (⇑g ∘ base) := g.smooth'.comp base.contDiff
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hs ht x (n:=j)
    (mod_cast le_top)) (by positivity : 0 ≤ ‖x‖^k)).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases he : iteratedFDeriv ℝ i (B ∘ diff) x = 0
  · rw [he,norm_zero,mul_zero,zero_mul,mul_zero]
    exact mul_nonneg (hc i) hg
  have hsupp : tsupport (B ∘ diff) ⊆ tsupport (⇑cutoff ∘ diff) :=
    closure_mono fun y hy hzero => hy (hz (diff y) hzero)
  have hx := strip_bound (hsupp (support_iteratedFDeriv_subset i he))
  have h1 : ‖iteratedFDeriv ℝ (j-i) (⇑g ∘ base) x‖ ≤
      ‖iteratedFDeriv ℝ (j-i) g (base x)‖ * ‖base‖^(j-i) := by
    have hd : ContDiff ℝ ∞ (⇑g) := g.smooth'
    rw [base.iteratedFDeriv_comp_right hd _ (i:=j-i) (by generalize j-i = a; exact mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have h2 : (1+‖base x‖)^k * ‖iteratedFDeriv ℝ (j-i) g (base x)‖ ≤
      2^k * jetSize k j g :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(k,j)) le_rfl (Nat.sub_le j i) g _
  calc
    _ ≤ (2*(1+‖base x‖))^k * ((j.choose i:ℝ) * A i *
        (‖iteratedFDeriv ℝ (j-i) g (base x)‖ * ‖base‖^(j-i))) := by
          have := hA i
          gcongr
          exact h i x
    _ = (j.choose i:ℝ) * A i * ‖base‖^(j-i) * 2^k *
        ((1+‖base x‖)^k * ‖iteratedFDeriv ℝ (j-i) g (base x)‖) := by rw [mul_pow]; ring
    _ ≤ (j.choose i:ℝ) * A i * ‖base‖^(j-i) * 2^k *
        (2^k * jetSize k j g) := mul_le_mul_of_nonneg_left h2 (by have := hA i; positivity)
    _ = _ := by unfold c; ring

/-- Lift a one-point test by a cutoff in the relative coordinate. -/
def lift : 𝓢(Space,ℂ) →L[ℂ] 𝓢(Sites,ℂ) :=
  SchwartzMap.mkCLM (fun g y => cutoff (diff y) • g (base y))
    (fun _ _ _ => smul_add _ _ _) (fun a g y => smul_comm (cutoff (diff y)) a (g (base y)))
    (fun g => (cutoff.contDiff.comp diff.contDiff).smul (g.smooth'.comp base.contDiff))
    (fun ⟨k,j⟩ => ⟨Finset.Iic (k,j),lift_bound cutoff cutoff.contDiff
      cutoff.hasCompactSupport (fun _ h => h) k j⟩)

theorem lift_apply (g : 𝓢(Space,ℂ)) (x : Sites) : lift g x = cutoff (diff x) • g (base x) :=
  rfl

theorem lift_translate (g : 𝓢(Space,ℂ)) (v : Space) :
    lift (orbitTranslate v g) = orbitTranslate (diag v) (lift g) := by
  ext x
  simp only [lift_apply,orbitTranslate_apply,map_add,
    show diff (diag v) = 0 from sub_self v,add_zero]
  rfl

end
end Paper.Occupied.TwoPoint
