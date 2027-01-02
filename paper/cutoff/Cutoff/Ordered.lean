import Cutoff.Charge
import Cutoff.Integral
import Cutoff.Startup

/-! # The creation and annihilation operators act on the bare density itself -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)
variable {t : ℝ}
include a

theorem ordered_flow (k : Lattice (CSide m B)) (U : GaugeField (Domain m B))
    (h : Regular (fermionLinks U)) (O : Grassmann (CSide m B)) :
    berezin (gaussian (onSpin chargeConj * overlap k (fermionLinks U)) * O) =
      beamZ (CSide m B) (acts (orderedAction k O) (changeM P (configuration _ U) M)) *
        massIntegral (CSide m B) := by
  let V : Skin m B := fun i => toE (U i)
  let x := starfish m B V (cue_from V).choose
  have w := (cone_sea j M a U h x).2
  rw [configuration_apply,corrected_vector P M V x,sized,w,Complex.ofReal_one,inv_one,one_smul]
  exact ordered_cone k j M a U h x O

open Classical in
lemma ordered_mask (r : t ≤ 1/480) (S : Config SU.group (Domain m B) → ℝ)
    (O : GaugeField (Domain m B) → Grassmann (CSide m B)) (U : GaugeField (Domain m B)) :
    let V := configuration _ U
    beamZ (CSide m B) (acts (orderedAction (opposite _) (O U))
      (if ∀ p, SU.group.chord (YM.Lattice.faceValue V p) ≤ t then
        Complex.exp (-(S V:ℂ)) • changeM P V M else 0)) * massIntegral (CSide m B) =
      (hard (CSide m B) t).indicator (fun W =>
        (Real.exp (-S (configuration _ W)):ℂ) * reading O W) U := by
  dsimp only
  split
  next h =>
    have v : U ∈ hard (CSide m B) t := h
    rw [Set.indicator_of_mem v,← Complex.ofReal_neg,← Complex.ofReal_exp,map_smul,
      beamZ,inner_smul_right,mul_assoc]
    exact congrArg ((Real.exp (-S (configuration _ U)):ℂ) * ·)
      (ordered_flow P M a (opposite _) U (twice_regular r v) (O U)).symm
  next h =>
    have v : U ∉ hard (CSide m B) t := h
    rw [Set.indicator_of_notMem v,map_zero,beamZ,inner_zero_right,zero_mul]

end Paper.CutComparison
end

/-! ## Exact normalized Haar transport of ordered insertions -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)
variable {t : ℝ} (r : t ≤ 1/480) (S : Config SU.group (Domain m B) → ℝ)
    (O : GaugeField (Domain m B) → Grassmann (mid m B))
include a r
open Classical

theorem ordered_integral :
    (∫ W, beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1)))
        (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
          Complex.exp (-(S W.1:ℂ)) • changeM P W.1 M else 0)) ∂city (mid m B)) *
      massIntegral (mid m B) =
    ∫ U in hard (mid m B) t,
      (Real.exp (-S (configuration _ U)):ℂ) * reading O U ∂gaugeMeasure (Domain m B) := by
  let l (V : Config SU.group (Domain m B)) := beamZ (mid m B) (acts
    (orderedAction (opposite _) (O ((configuration _).symm V)))
    (if ∀ p, SU.group.chord (YM.Lattice.faceValue V p) ≤ t then
      Complex.exp (-(S V:ℂ)) • changeM P V M else 0))
  change (∫ W, l W.1 ∂city _) * _ = _
  rw [city_integral,← integral_mul_const,← integral_indicator (hard_closed _ _).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change l (configuration _ U) * _ = _
  simp only [l,MeasurableEquiv.symm_apply_apply]
  exact ordered_mask P M a r S O U

theorem ordered_finite (q : Continuous (fun U => S (configuration _ U))) (v : Tame O) :
    Integrable (fun W => beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1)))
        (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
          Complex.exp (-(S W.1:ℂ)) • changeM P W.1 M else 0))) (city (mid m B)) := by
  let l (V : Config SU.group (Domain m B)) := beamZ (mid m B) (acts
    (orderedAction (opposite _) (O ((configuration _).symm V)))
    (if ∀ p, SU.group.chord (YM.Lattice.faceValue V p) ≤ t then
      Complex.exp (-(S V:ℂ)) • changeM P V M else 0))
  suffices i : Integrable l (prior SU.group (Domain m B)) from i.comp_fst _
  apply ((product_haar (Domain m B)).integrable_comp_emb (configuration _).measurableEmbedding).mp
  apply (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (mass_ne (N:=mid m B))) _).mp
  refine ((hard_integrable r q v).integrable_indicator (hard_closed _ _).measurableSet).congr
    (ae_of_all _ fun U => ?_)
  simp only [l,Function.comp_apply,MeasurableEquiv.symm_apply_apply]
  exact (ordered_mask P M a r S O U).symm

end Paper.CutComparison
end

/-! ## Exact ordered-source quotient for the bare step of the block flow -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e)
open YM.WilsonStartup YM.CF.Vale
variable {t : ℝ} (r : t ≤ 1/480) (A : RG.Clip) (β : ℝ)
open Classical
variable (O : GaugeField (Domain m B) → Grassmann (mid m B))
include r

theorem ordered_startup :
    let S := fun V : Config SU.group (Domain m B) => β *
      (((Wilson.energy (G:=SU.group) (n:=Domain m B) V -
        ∑ p : FineFace (mid m B), Design.bulk A * WilsonStartup.residual SU.group (n:=Domain m B) p V) +
      (Wilson.energy (G:=SU.group) (n:=Domain m B) (Reef.echo V) -
        ∑ p : FineFace (mid m B), Design.bulk A *
          WilsonStartup.residual SU.group (n:=Domain m B) p (Reef.echo V))) / 2)
    (∫ W, beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1)))
        (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
          Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0)) ∂city (mid m B)) * massIntegral (mid m B) =
      startup A β t O := by
  intro S
  refine (ordered_integral P babyM rfl r S O).trans ?_
  unfold startup
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [show S (configuration _ U) = _ from congrFun (reflected_action A β) U]

theorem ordered_partition (p : 0 < t) (v : Tame O) (R : GramM (mid m B)) (L' : Loom (mid m B)) :
    let S := fun V : Config SU.group (Domain m B) => β *
      (((Wilson.energy (G:=SU.group) (n:=Domain m B) V -
        ∑ p : FineFace (mid m B), Design.bulk A * WilsonStartup.residual SU.group (n:=Domain m B) p V) +
      (Wilson.energy (G:=SU.group) (n:=Domain m B) (Reef.echo V) -
        ∑ p : FineFace (mid m B), Design.bulk A *
          WilsonStartup.residual SU.group (n:=Domain m B) p (Reef.echo V))) / 2)
    (∀ᵐ W ∂city (mid m B), denZ R P L' W =
      if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0) →
    Integrable (fun W => beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1))) (denZ R P L' W))) (city (mid m B)) ∧
    0 < partitionZ R P L' ∧ startup (N:=mid m B) A β t 1 ≠ 0 ∧
    (∫ W, beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1))) (denZ R P L' W)) ∂city (mid m B)) / partitionZ R P L' =
      startup A β t O / startup (N:=mid m B) A β t 1 := by
  intro S d
  have c : Continuous (fun U => S (configuration _ U)) := by
    rw [show (fun U => S (configuration _ U)) = _ from reflected_action A β]
    exact startup_ct A β _
  have h : (fun W => beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1))) (denZ R P L' W))) =ᵐ[city (mid m B)]
      (fun W => beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1)))
        (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
          Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0))) := by
    exact d.mono fun W w => congrArg (fun z => beamZ _ (acts _ z)) w
  obtain ⟨b,y⟩ := bare_integral P r A β p R L' d
  refine ⟨(ordered_finite P babyM rfl r S O c v).congr h.symm,b,?_,?_⟩
  · rw [← y]
    exact mul_ne_zero b.ne' mass_ne
  rw [integral_congr_ae h,← y,← ordered_startup P r A β O,mul_div_mul_right _ _ mass_ne]

end Paper.CutComparison
end

/-! ## The original ordered correlation differs from its bare flow reading by the centered face sums -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e)
open YM.WilsonStartup YM.CF.Vale
variable {t : ℝ} (r : t ≤ 1/480) (A : RG.Clip) (β : ℝ)
open Classical
include r

theorem correlation_difference (p : 0 < t) {c : SU2 → ℝ} (h : IsCutoff c)
    {s : ℝ} (u : ∀ g, size g ≤ s → c g = 1) (b : t ≤ s)
    (lβ : 0 ≤ β) (dA : A.direct ≤ 1) (R : GramM (mid m B)) (L' : Loom (mid m B))
    {k : ℕ} (Z : Matrix Field Field ℂ) (l : Fin k → Field)
    (d : ℝ) (f : (Fin k → Space) → ℂ)
    (n : FineFace (mid m B) → ℕ) (w : Function.Injective n) :
    let S := fun V : Config SU.group (Domain m B) => β *
      (((Wilson.energy (G:=SU.group) (n:=Domain m B) V -
        ∑ p : FineFace (mid m B), Design.bulk A * WilsonStartup.residual SU.group (n:=Domain m B) p V) +
      (Wilson.energy (G:=SU.group) (n:=Domain m B) (Reef.echo V) -
        ∑ p : FineFace (mid m B), Design.bulk A *
          WilsonStartup.residual SU.group (n:=Domain m B) p (Reef.echo V))) / 2)
    let O := smeared (N:=mid m B) Z l d f
    (∀ᵐ W ∂city (mid m B), denZ R P L' W =
      if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0) →
    Integrable (fun W => beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1))) (denZ R P L' W))) (city (mid m B)) ∧
    0 < partitionZ R P L' ∧
    latticeCorrelation (N:=mid m B) d β c Z l f - (∫ W, beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1))) (denZ R P L' W)) ∂city (mid m B)) / partitionZ R P L' =
      ∑ y, let F := univ.filter fun i => n i < n y
        increment β c t O F y - actionIncrement β c t (β * Design.bulk A) O F y := by
  intro S O a
  obtain ⟨i,z,_,j⟩ := ordered_partition P r A β O p (smeared_smooth Z l d f).tame R L' a
  refine ⟨i,z,?_⟩
  rw [j,← startup_ratio A β u b O]
  exact combined β h p (mul_nonneg lβ (show 0 ≤ Design.bulk A from sub_nonneg.mpr dA))
    Z l d f n w

end Paper.CutComparison
end
