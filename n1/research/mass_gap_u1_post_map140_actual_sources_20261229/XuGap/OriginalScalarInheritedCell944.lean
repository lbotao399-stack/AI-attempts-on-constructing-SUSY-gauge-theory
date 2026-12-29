import XuGap.OriginalScalarRootedPairBudget944

/-! Original Stationary §4 inherited ordinary-pair kernel: use the
actual combined radius and the small/large path split. One anchor
per gauge site, so a coarse cell has exactly L^4 fine anchors.
Winding terms have their own pre-paid rate/period comparison. -/
namespace XuGap
open scoped BigOperators
noncomputable section

theorem originalScalarRadiusSplit944 (a L R t C E:ℝ) (ha:0≤a) (hR:1≤R) (hL:L=R^2)
    (ht:0≤t) (hC:0≤C) (hs:t≤R→E≤C*t/L^5)
    (hl:R≤t→E≤(C/L^4)*((1+t/L)*Real.exp (a*(t/L)))):
    E≤(2*C/(L^4*R))*((1+t)*Real.exp (a*t)):=by
  have hL0:0<L:=by rw [hL]; positivity
  have hR0:0<R:=by linarith
  rcases le_total t R with h|h
  · apply le_trans (hs h)
    apply le_trans (originalScalarRadiusSmall944 a L R t C ha hR hL ht h hC)
    gcongr; linarith
  · apply le_trans (hl h)
    calc
      _≤(C/L^4)*((2/R)*((1+t)*Real.exp (a*t))):=
        mul_le_mul_of_nonneg_left (originalScalarRadiusLarge944 a L R t ha hR hL h) (by positivity)
      _=_:=by ring

theorem originalScalarInheritedAnchor944 {I Q:Type*} [Fintype I] [Fintype Q]
    (a L R C:ℝ) (ha:0≤a) (hR:1≤R) (hL:L=R^2) (hC:0≤C)
    (c t:I→ℝ) (ht:∀ i,0≤t i) (w:Q→Q→ℝ) (hw:∀ q r,0≤w q r)
    (x y:I→Q→ℝ) (x0 y0:Q→ℝ) (hzero:∑ i,c i=0)
    (hs:∀ i,t i≤R→ originalScalarCombinedCost944 w
      (fun q r=>x i q*y i r-x0 q*y0 r)≤C*t i/L^5)
    (hl:∀ i,R≤t i→ originalScalarCombinedCost944 w
      (fun q r=>x i q*y i r-x0 q*y0 r)≤(C/L^4)*((1+t i/L)*Real.exp (a*(t i/L)))):
    originalScalarCombinedCost944 w (fun q r=>∑ i,c i*(x i q*y i r))≤
      (2*C/(L^4*R))*(∑ i,|c i| *((1+t i)*Real.exp (a*t i))) :=by
  apply originalScalarCombinedPairBudget944 c (fun i=>(1+t i)*Real.exp (a*t i)) w
    x y x0 y0 hzero hw _
  intro i
  exact originalScalarRadiusSplit944 a L R (t i) C _ ha hR hL (ht i) hC (hs i) (hl i)

theorem originalScalarInheritedCell944 (L:ℕ) (hL:0<L) (R C M:ℝ) (hR:0<R)
    (f:(Fin 4→Fin L)→ℝ)
    (hf:∀ o,f o≤(2*C/((L:ℝ)^4*R))*M):
    ∑ o,f o≤(2*C/R)*M:=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  calc
    _≤∑ _o:Fin 4→Fin L,(2*C/((L:ℝ)^4*R))*M:=Finset.sum_le_sum fun o _=>hf o
    _=((L:ℝ)^4)*((2*C/((L:ℝ)^4*R))*M):=by simp [Fintype.card_pi,nsmul_eq_mul]
    _=_:=by field_simp; ring

#print axioms originalScalarRadiusSplit944
#print axioms originalScalarInheritedAnchor944
#print axioms originalScalarInheritedCell944
end
end XuGap
