import Cutoff.Region
import ActualSmoothCommonTopJan02

/-! Exact same-law finite marked integral for the newly selected smooth
physical finest intake. No hard event and no centered cutoff/action
difference term. Source candidate pending actual compiled imports. -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace
open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
open YM.CF.Py.Rate
variable {m B L : Side} {j : ℕ} {ho : Odd L.val}
  {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e)
open Classical

/-- Exact positive scalar removed per actual sorted physical fine face. -/
def physicalTopConstantJan02 (N : Side) (β : ℝ) (c : SU2→ℝ) : ℝ :=
  (Real.exp β * c 1)^(Fintype.card (FineFace N))

theorem physicalTopConstantPosJan02 (N : Side) (β : ℝ) {c : SU2→ℝ}
    (hc : IsCutoff c) : 0<physicalTopConstantJan02 N β c := by
  unfold physicalTopConstantJan02
  exact pow_pos (mul_pos (Real.exp_pos _) hc.one) _

/-- Target normalized weight equals literal native positive-face product;
no cutoff plateau assumption. -/
theorem physicalTopWeightJan02 (N : Side) (β : ℝ) {c : SU2→ℝ}
    (hc : IsCutoff c) (kfun : ℝ→ℝ)
    (htrace : ∀ g, c g=kfun (trace g.val).re)
    (U : GaugeField (N*2)) :
    wilsonWeight β c U =
      physicalTopConstantJan02 N β c *
      ∏ p : FineFace N,
        let g := YM.Lattice.faceValue (configuration _ U) p
        Real.exp (-β * SU.group.price g) *
          (kfun (Matrix.trace (SU.fund g)).re/kfun 2) := by
  have h1 : c 1=kfun 2 := by
    rw [htrace]; norm_num [trace_one]
  have h2 : kfun 2≠0 := by rw [←h1]; exact hc.one.ne'
  have hface (p : FineFace N) :
      factor β c (plaquette U p.1 p.2.val.1 p.2.val.2) =
      (Real.exp β*c 1) *
      (Real.exp (-β * SU.group.price (YM.Lattice.faceValue (configuration _ U) p)) *
          (kfun (trace (SU.fund (YM.Lattice.faceValue (configuration _ U) p))).re/kfun 2)) := by
    rw [factor,htrace,configuration_apply,face_price]
    have he : (trace (SU.fund (YM.Lattice.faceValue (fun e=> toE (U e)) p))).re =
      (trace (plaquette U p.1 p.2.val.1 p.2.val.2).val).re := by
      have h := face_price U p
      change 1-(trace (SU.fund (YM.Lattice.faceValue (fun e=>toE (U e)) p))).re/2 = _ at h
      linarith
    rw [he,h1]
    rw [show β/2 * (trace (plaquette U p.1 p.2.val.1 p.2.val.2).val).re =
      β + (-β * (1-(trace (plaquette U p.1 p.2.val.1 p.2.val.2).val).re/2)) from by ring,
      Real.exp_add]
    field_simp
    ring
  rw [wilson_faces,physicalTopConstantJan02]
  simp_rw [hface,Finset.prod_mul_distrib,prod_const,card_univ]

/-- Pointwise undivided marked identity including every zero-weight point.
Regularity is needed only on actual nonzero physical weight, so no inverse
of a possibly singular overlap matrix enters. -/
theorem physicalTopOrderedPointJan02 (β : ℝ) {c : SU2→ℝ}
    (hc : IsCutoff c)
    (O : GaugeField (Domain m B) → Grassmann (mid m B))
    (U : GaugeField (Domain m B)) :
    (physicalTopConstantJan02 (mid m B) β c:ℂ) *
      (beamZ (mid m B) (acts (orderedAction (opposite _) (O U))
        (((wilsonWeight β c U / physicalTopConstantJan02 (mid m B) β c:ℝ):ℂ) •
          changeM P (configuration _ U) babyM))) *
      massIntegral (mid m B) =
      (wilsonWeight β c U:ℂ) * reading O U := by
  have hC := physicalTopConstantPosJan02 (mid m B) β hc
  by_cases hU : wilsonWeight β c U=0
  · simp [hU,beamZ]
  have hreg := (wilsonFamily (mid m B) β hc).regular U hU
  have ho := ordered_flow P babyM rfl (opposite _) U hreg (O U)
  rw [map_smul,beamZ,inner_smul_right,Complex.ofReal_div]
  change _ = _ * berezin (gaussian (onSpin chargeConj * overlap (opposite _) (fermionLinks U))*O U)
  rw [ho]
  field_simp [Complex.ofReal_ne_zero.mpr hC.ne']
  ring

/-- Direct marked finite Haar integral and positive physical denominator
for ANY tame ordered source and every finite physical top with its actual
smooth representation. All scalar constants removed/restored once. -/
theorem physicalTopOrderedIntegralJan02 (β κ : ℝ) {c : SU2→ℝ}
    (hc : IsCutoff c) (kfun : ℝ→ℝ)
    (htrace : ∀ g, c g=kfun (trace g.val).re)
    (O : GaugeField (Domain m B) → Grassmann (mid m B))
    (v : Tame O) (R : GramM (mid m B)) (S : Loom (mid m B))
    (hTop : ∀ᵐ W ∂city (mid m B), denZ R P S W =
        actualSmoothBareRawJan02 (U:=P) kfun κ (β+2*κ) W) :
    Integrable (fun W => beamZ (mid m B)
       (acts (orderedAction (opposite _) (O ((configuration _).symm W.1)))
          (denZ R P S W))) (city (mid m B)) ∧
    (physicalTopConstantJan02 (mid m B) β c:ℂ) *
      (∫ W, beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1))) (denZ R P S W))
        ∂city (mid m B)) * massIntegral (mid m B) = latticeIntegral β c O := by
  let C := physicalTopConstantJan02 (mid m B) β c
  have hC : 0<C := physicalTopConstantPosJan02 _ β hc
  let l (V : Config SU.group (Domain m B)) := beamZ (mid m B)
    (acts (orderedAction (opposite _) (O ((configuration _).symm V)))
      (((wilsonWeight β c ((configuration _).symm V)/C:ℝ):ℂ) • changeM P V babyM))
  have hNative (W : Orbit (mid m B)) :
      actualSmoothBareRawJan02 (U:=P) kfun κ (β+2*κ) W =
        (((wilsonWeight β c ((configuration _).symm W.1)/C:ℝ):ℂ) • changeM P W.1 babyM) := by
    unfold actualSmoothBareRawJan02 C
    have q := physicalTopWeightJan02 (mid m B) β hc kfun htrace ((configuration _).symm W.1)
    rw [MeasurableEquiv.apply_symm_apply] at q
    rw [show β+2*κ-2*κ=β from by ring,q,mul_div_cancel_left₀ _ hC.ne']
  have he : (fun W => beamZ (mid m B)
      (acts (orderedAction (opposite _) (O ((configuration _).symm W.1)))
        (denZ R P S W))) =ᵐ[city (mid m B)] fun W=>l W.1 :=
    hTop.mono fun W h => by rw [h,hNative]; rfl
  have hp (U : GaugeField (Domain m B)) :
      (C:ℂ)*l (configuration _ U)*massIntegral (mid m B)=
        (wilsonWeight β c U:ℂ)*reading O U := by
    unfold l C
    simp only [MeasurableEquiv.symm_apply_apply]
    exact physicalTopOrderedPointJan02 P β hc O U
  have hRead := read_finite hc β v
  have hi : Integrable l (prior SU.group (Domain m B)) := by
    apply ((product_haar (Domain m B)).integrable_comp_emb (configuration _).measurableEmbedding).mp
    have h0 : Integrable (fun U => (C:ℂ)*l (configuration _ U)*massIntegral (mid m B))
      (gaugeMeasure (Domain m B)) :=
      hRead.congr (ae_of_all _ fun U=> (hp U).symm)
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hC.ne')) _).mp
      ((integrable_mul_const_iff (isUnit_iff_ne_zero.mpr mass_ne) _).mp h0)
  refine ⟨(hi.comp_fst _).congr he.symm,?_⟩
  rw [integral_congr_ae he,city_integral,← integral_const_mul,← integral_mul_const]
  unfold latticeIntegral
  refine integral_congr_ae (ae_of_all _ fun U=> ?_)
  exact hp U

/-- The actual time-ordered smeared mark of #3125; its normalized integral
now equals the target correlation directly, rather than differing by
the two sharp/tilted increments. The old face-order n is unnecessary. -/
theorem physicalMarkedCorrelationJan02 (β κ : ℝ) {c : SU2→ℝ}
    (hc : IsCutoff c) (kfun : ℝ→ℝ) (htrace : ∀ g,c g=kfun (trace g.val).re)
    (R : GramM (mid m B)) (S : Loom (mid m B))
    {k : ℕ} (Z : Matrix Field Field ℂ) (l : Fin k→Field)
    (d : ℝ) (f : (Fin k→Space)→ℂ)
    (hTop : ∀ᵐ W ∂city (mid m B), denZ R P S W =
        actualSmoothBareRawJan02 (U:=P) kfun κ (β+2*κ) W) :
    Integrable (fun W=>beamZ (mid m B) (acts
      (rootEvaluation Z l d f _ W.1) (denZ R P S W))) (city (mid m B)) ∧
    0<partitionZ R P S ∧
    latticeCorrelation (N:=mid m B) d β c Z l f =
      (∫ W, beamZ (mid m B) (acts (rootEvaluation Z l d f _ W.1)
        (denZ R P S W)) ∂city (mid m B))/partitionZ R P S := by
  let O := smeared (N:=mid m B) Z l d f
  obtain ⟨hi,hn⟩ := physicalTopOrderedIntegralJan02 P β κ hc kfun htrace O
    (smeared_smooth Z l d f).tame R S hTop
  obtain ⟨_,hd⟩ := physicalTopOrderedIntegralJan02 P β κ hc kfun htrace
    (fun _=>1) (tame_const (1:Grassmann (mid m B))) R S hTop
  have hRead (W : Orbit (mid m B)) : beamZ (mid m B) (acts
      (rootEvaluation Z l d f _ W.1) (denZ R P S W)) =
      beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1))) (denZ R P S W)) :=
    mark_read ..
  simp_rw [←hRead] at hi hn
  have hd' : (physicalTopConstantJan02 (mid m B) β c:ℂ) * partitionZ R P S *
      massIntegral (mid m B) = latticeIntegral β c (fun _=>1) := by
    simpa [partitionZ,map_one,act_one] using hd
  have hp := ((step03 (N:=mid m B)).2.2.1 β c hc).2.1
  have hC := physicalTopConstantPosJan02 (mid m B) β hc
  rw [←hd',mul_div_assoc,div_self mass_ne,mul_one] at hp
  have hz : 0<partitionZ R P S := by
    exact pos_of_mul_pos_left hp (by exact_mod_cast hC.le)
  refine ⟨hi,hz,?_⟩
  -- This last rewrite uses the exact target smeared expectation definition.
  rw [smeared_eval hc,expectation,←hn,←hd',
      mul_div_mul_right _ _ mass_ne,mul_div_mul_left _ _
        (Complex.ofReal_ne_zero.mpr hC.ne')]

end Paper.CutComparison
end
