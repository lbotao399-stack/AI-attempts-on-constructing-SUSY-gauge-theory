import Mathlib

/-! Original overlap reset equations (1)–(7): exact positive log
correction, short constant with signed exceptional attachment,
and extracted beta with opposite residual subtraction. -/
noncomputable section
namespace XuGap.ActualU03ResetScalar948
open scoped BigOperators

theorem split_short (χ f c:ℝ) : χ*f=c+χ*(f-c)-(1-χ)*c := by ring

theorem finite_short_split {I:Type*} [Fintype I] (χ f c:I→ℝ) :
    (∑ i,χ i*f i)=(∑ i,c i)+(∑ i,χ i*(f i-c i))-(∑ i,(1-χ i)*c i) := by
  calc
    _ = ∑ i,(c i+χ i*(f i-c i)-(1-χ i)*c i):=Finset.sum_congr rfl (fun i _=>split_short _ _ _)
    _ = _:=by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem extracted_log (u β m Δ S R c:ℝ) :
    u-(β+m)*S+R = (u+c)-(β+m-Δ)*S+(R-c-Δ*S) := by ring

theorem exact_density_reentry (u β m Δ S R c:ℝ) (ket:ℂ) :
    (Real.exp (u-(β+m)*S+R):ℂ)*ket =
      (Real.exp ((u+c)-(β+m-Δ)*S+(R-c-Δ*S)):ℂ)*ket := by rw [extracted_log]

theorem clipped_gauge_delta {A:Type*} (G:(A→ℝ)→ₗ[ℝ]ℝ) (S R:A→ℝ)
    (hS:G S≠0) :
    let δ:=G R/G S
    G (R-δ • S)=0 := by
  dsimp
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hS,sub_self]

end XuGap.ActualU03ResetScalar948
end
#print axioms XuGap.ActualU03ResetScalar948.split_short
#print axioms XuGap.ActualU03ResetScalar948.finite_short_split
#print axioms XuGap.ActualU03ResetScalar948.exact_density_reentry
#print axioms XuGap.ActualU03ResetScalar948.clipped_gauge_delta
