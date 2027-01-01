import Step05ActualFirstChronologicalLocalSelectedIntegrated432
import Step05ActualFirstHeldPostGraphLogBorel432
import ActualPreviousUsedCoefficientJointMeasurable432

/-! The first actual local output coefficient on its genuine joint
frozen/reference parameter and Used coordinates. Fixed structural
chart and true whole Γ owners. Physical signed integral has no
positive packet tilt inserted. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualExteriorCoefficientRead851 NativeSchwartz
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {Par ι:Type*}[MeasurableSpace Par][Fintype ι][DecidableEq ι]
local notation "Z" => Par×(ι→ℝ)
variable {Y Seed F B C K A H Fr De Tag Pr γ κ χ:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype γ][Fintype κ][Fintype χ]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
local instance : DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (β:ℂ)

def actualFirstJointSelectedOwnerFactor432
    (o:originalFullSeedComponent851 G.sites G.r)(z:Z):ℂ:=
  (∏l∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors o,actualMandatoryValue G V β l z)*
  (∏l∈originalFullFrozenFor851 G.sites G.r G.frozen G.fsite o,actualFrozenValue V l z)

def actualFirstJointLocalOwnerWeight432
    (ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)(z:Z):ℂ:=by
  classical
  exact if ∀j:κ,R^2≤∑k:χ,(z.2 (e (j,k)))^2 then
    (∏o∈Owners,actualFirstJointSelectedOwnerFactor432 G V β o z)*(∏g,ratio g z)*score z
  else 0

theorem actualFirstJointSelectedOwnerFactorBorel432
    (o:originalFullSeedComponent851 G.sites G.r)
    (hm:∀l,Measurable (actualMandatoryValue G V β l))
    (hf:∀l,Measurable (actualFrozenValue V l)):
    Measurable (actualFirstJointSelectedOwnerFactor432 G V β o):=by
  classical
  exact (Finset.measurable_prod _ (fun l _=>hm l)).mul
    (Finset.measurable_prod _ (fun l _=>hf l))

theorem actualFirstJointLocalOwnerWeightBorel432
    (ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)
    (hm:∀l,Measurable (actualMandatoryValue G V β l))
    (hf:∀l,Measurable (actualFrozenValue V l))
    (hr:∀g,Measurable (ratio g))(hs:Measurable score):
    Measurable (actualFirstJointLocalOwnerWeight432 G V Owners β ratio score e R):=by
  classical
  have hS:MeasurableSet {z:Z|∀j:κ,R^2≤∑k:χ,(z.2 (e (j,k)))^2}:=by
    rw [show {z:Z|∀j:κ,R^2≤∑k:χ,(z.2 (e (j,k)))^2}=
      ⋂j:κ,{z:Z|R^2≤∑k:χ,(z.2 (e (j,k)))^2} by ext z; simp]
    exact MeasurableSet.iInter (fun j=>measurableSet_le measurable_const
      (Finset.measurable_sum _ (fun k _=>((measurable_pi_apply (e (j,k))).comp measurable_snd).pow_const 2)))
  exact Measurable.ite hS
    (((Finset.measurable_prod _ (fun o _=>actualFirstJointSelectedOwnerFactorBorel432 G V β o hm hf)).mul
      (Finset.measurable_prod _ (fun g _=>hr g))).mul hs) measurable_const

def actualFirstJointOwnerValueSection432 (p:Par):
    ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
      (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr) where
  rows z:=V.rows (p,z)
  cur z:=V.cur (p,z)
  mean z:=V.mean (p,z)
  sg z:=V.sg (p,z)
  detLog z:=V.detLog (p,z)
  likelihood z:=V.likelihood (p,z)
  profile z:=V.profile (p,z)

theorem actualFirstJointOwnerFactorSection432
    (p:Par)(z:ι→ℝ)(o:originalFullSeedComponent851 G.sites G.r):
    actualFirstJointSelectedOwnerFactor432 G V β o (p,z)=
      actualOldReverseSelectedOwnerFactor432 G (actualFirstJointOwnerValueSection432 V p) β o z:=rfl

theorem actualFirstJointLocalWeightSection432
    (ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)(p:Par)(z:ι→ℝ)(base:ℂ):
    base*actualFirstJointLocalOwnerWeight432 G V Owners β ratio score e R (p,z)=
      actualOldReverseLocalOwnerScalarWeight432 G (actualFirstJointOwnerValueSection432 V p)
        Owners β (fun g u=>ratio g (p,u))
        (fun u=>if ∀j:κ,R^2≤∑k:χ,(u (e (j,k)))^2 then base else 0)
        (fun u=>score (p,u)) z:=by
  classical
  by_cases h:∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2
  · simp only [actualFirstJointLocalOwnerWeight432,if_pos h,actualOldReverseLocalOwnerScalarWeight432,
      actualFirstJointOwnerFactorSection432]
    ring
  · simp [actualFirstJointLocalOwnerWeight432,actualOldReverseLocalOwnerScalarWeight432,h]

variable {Out:Type*}[Fintype Out][LinearOrder Out]
variable (W:Z→ExteriorAlgebra ℂ (Out→₀ℂ))
variable (Q:Par→Matrix ι ι ℝ)(ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)

def actualFirstJointLocalSignedCoefficient432 (out:Finset Out)(p:Par):ℂ:=
  ∫z:ι→ℝ,actualOutputCoefficient out (W (p,z))*
    actualFirstJointLocalOwnerWeight432 G V Owners β ratio score e R (p,z)*
    actualComplexDensity (Q p) β z

theorem actualFirstJointLocalSignedCoefficientSection432 (out:Finset Out)(p:Par):
    actualFirstJointLocalSignedCoefficient432 G V Owners β W Q ratio score e R out p=
      ∫z:ι→ℝ,actualOldReverseLocalOwnerScalarWeight432 G (actualFirstJointOwnerValueSection432 V p)
        Owners β (fun g u=>ratio g (p,u))
        (fun u=>if ∀j:κ,R^2≤∑k:χ,(u (e (j,k)))^2 then actualOutputCoefficient out (W (p,u)) else 0)
        (fun u=>score (p,u)) z*actualComplexDensity (Q p) β z:=by
  unfold actualFirstJointLocalSignedCoefficient432
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z=>by
    have hs:=actualFirstJointLocalWeightSection432 G V Owners β ratio score e R p z
      (actualOutputCoefficient out (W (p,z)))
    rw [hs]
    rfl)
-- The right side in this section identity uses the same base at the
-- evaluated z; equality of functions is not needed outside that point.

theorem actualFirstJointLocalSignedCoefficientBorel432 (out:Finset Out)
    (hQ:∀p,(Q p).PosDef)(hQm:∀i j,Measurable (fun p=>Q p i j))(hβ:0<β.re)
    (hW:actualHeldExteriorBorel432 W)
    (hm:∀l,Measurable (actualMandatoryValue G V β l))
    (hf:∀l,Measurable (actualFrozenValue V l))
    (hr:∀g,Measurable (ratio g))(hs:Measurable score):
    Measurable (actualFirstJointLocalSignedCoefficient432 G V Owners β W Q ratio score e R out):=
  actualPreviousUsedCoefficient_measurable432 Q hQ hQm β hβ _ _ (hW out)
    (actualFirstJointLocalOwnerWeightBorel432 G V Owners β ratio score e R hm hf hr hs)

theorem actualFirstJointLocalSignedCoefficientOuterIntegrable432 (out:Finset Out)
    (hQ:∀p,(Q p).PosDef)(hQm:∀i j,Measurable (fun p=>Q p i j))(hβ:0<β.re)
    (hW:actualHeldExteriorBorel432 W)
    (hm:∀l,Measurable (actualMandatoryValue G V β l))
    (hf:∀l,Measurable (actualFrozenValue V l))
    (hr:∀g,Measurable (ratio g))(hs:Measurable score)
    (μ:Measure Par)[IsFiniteMeasure μ](cap:ℝ)(hcap:0≤cap)
    (hPrice:∀p,‖actualFirstJointLocalSignedCoefficient432 G V Owners β W Q ratio score e R out p‖≤cap):
    Integrable (actualFirstJointLocalSignedCoefficient432 G V Owners β W Q ratio score e R out) μ:=by
  have hm':=actualFirstJointLocalSignedCoefficientBorel432 G V Owners β W Q ratio score e R
    out hQ hQm hβ hW hm hf hr hs
  exact (integrable_const cap).mono' hm'.aestronglyMeasurable (Filter.Eventually.of_forall hPrice)

end
end Step17Source.Occupied.Marked
