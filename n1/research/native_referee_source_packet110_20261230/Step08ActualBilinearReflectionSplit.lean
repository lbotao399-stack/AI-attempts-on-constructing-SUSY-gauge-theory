import Paper.Bilinear
import Step08ActualLatticeReflection
import Step08ActualSiteSpinSelector
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

/-- Literal actual site-and-colour spin selector. -/
abbrev siteSpinInsert (x : Lattice N) (a : Fin 3) : Matrix (Fin 4) (Component N) ℂ :=
  SiteSelector.insert x a

theorem siteSpinInsert_gen (x : Lattice N) (a : Fin 3) (α : Fin 4) :
    subst (siteSpinInsert x a) (gen α)=gluino (x,α,a) := by
  rw [subst_gen]
  simp [siteSpinInsert,SiteSelector.insert,SiteSelectorKernel.insert]
  rfl

theorem siteSpinInsert_frame (cut : Lattice N) (μ : Fin 4) (x : Lattice N) (a : Fin 3) :
    siteSpinInsert x a*reflectionSourceFrame cut μ=
      reflectionSpin μ*siteSpinInsert (reflectSite cut μ x) a :=
  SiteSelector.frame_right cut μ x a

def chiralBilinearSpinMatrix (u : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
    chargeConj*((1/2:ℂ) • (1+(if u then 1 else -1 : ℂ) • gammaFive))

theorem reflectionSpin_chiralBilinear (μ : Fin 4) (u : Bool) :
    (reflectionSpin μ)ᵀ*chiralBilinearSpinMatrix u*reflectionSpin μ=chiralBilinearSpinMatrix (!u) := by
  let S := reflectionSpin μ
  have hs : S*S=1 := (actual_author_reflection_quarter_binding μ).1
  have hc : Sᵀ*chargeConj*S=chargeConj := (actual_author_reflection_quarter_binding μ).2.1
  have hg : S*gammaFive*S= -gammaFive := (actual_author_reflection_quarter_binding μ).2.2.1
  have hcg : Sᵀ*(chargeConj*gammaFive)*S= -(chargeConj*gammaFive) := by
    calc
      _ = (Sᵀ*chargeConj*S)*(S*gammaFive*S) := by
        nth_rw 1 [← one_mul gammaFive,← hs]
        noncomm_ring
      _ = _ := by rw [hc,hg,mul_neg]
  change Sᵀ*chiralBilinearSpinMatrix u*S=_
  unfold chiralBilinearSpinMatrix
  simp only [mul_smul_comm,smul_mul_assoc,mul_add,mul_one,add_mul,← mul_assoc]
  -- same matrix products are parenthesized in the finite author basis
  rw [hc]
  have hcg' : Sᵀ*chargeConj*gammaFive*S= -(chargeConj*gammaFive) := by
    rw [mul_assoc Sᵀ chargeConj gammaFive,hcg]
  rw [hcg']
  cases u <;> simp

theorem plainBilinear_site_form (x : Lattice N) (u : Bool) :
    plainBilinear x u=
      ∑ a, (2:ℂ) • subst (siteSpinInsert x a) (form (chiralBilinearSpinMatrix u)) := by
  change (∑ α, ∑ β, ∑ a, chiralBilinearSpinMatrix u α β • (gluino (x,α,a)*gluino (x,β,a)))=_
  unfold form
  simp only [map_smul,map_sum,map_mul,siteSpinInsert_gen,smul_smul]
  simp only [show (2:ℂ)*(1/2)=1 by norm_num,one_smul]
  calc
    _ = ∑ α, ∑ a, ∑ β, chiralBilinearSpinMatrix u α β • (gluino (x,α,a)*gluino (x,β,a)) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- Exact pointwise source relation for the actual two chiral bilinears;
reflection exchanges the two while preserving the same physical normalization. -/
theorem actual_plainBilinear_reflection (cut : Lattice N) (μ : Fin 4) (x : Lattice N) (u : Bool) :
    subst (reflectionSourceFrame cut μ) (plainBilinear x u)=
      plainBilinear (reflectSite cut μ x) (!u) := by
  rw [plainBilinear_site_form,plainBilinear_site_form,map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [map_smul,subst_comp,siteSpinInsert_frame,← subst_comp,subst_form,reflectionSpin_chiralBilinear]

theorem actual_latticeField_bilinear_reflection (cut : Lattice N) (μ : Fin 4)
    (x : Lattice N) (u : Bool) (U V : GaugeField (N*2)) :
    subst (reflectionSourceFrame cut μ) (latticeField x U (.bilinear u))=
      latticeField (reflectSite cut μ x) V (.bilinear (!u)) := by
  change subst _ (plainBilinear x u-6 • (1:Grassmann N))=
    plainBilinear (reflectSite cut μ x) (!u)-6 • (1:Grassmann N)
  rw [map_sub,actual_plainBilinear_reflection,map_nsmul,map_one]

#print axioms siteSpinInsert_gen
#print axioms siteSpinInsert_frame
#print axioms reflectionSpin_chiralBilinear
#print axioms actual_plainBilinear_reflection
#print axioms actual_latticeField_bilinear_reflection
end
end Paper
