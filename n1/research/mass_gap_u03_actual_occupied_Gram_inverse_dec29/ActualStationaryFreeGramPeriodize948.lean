import XuGap.NativeFourier947

/-! Exact finite shifted-momentum read of the original absolute cover
Fourier series. The same literal cover labels are projected to the
native coarse torus. Their actual winding/holonomy phase is retained
before the endpoint sum. No choice of shortest lift or volume factor. -/
noncomputable section
namespace XuGap.ActualStationaryFreeGramPeriodize948
open scoped BigOperators
open XuGap.NativeFourier947
variable {N:ℕ} [NeZero N] {Γ:Type*}

theorem character_read (x y:Site (N:=N)):
    ((N:ℂ)^4)⁻¹ * ∑ k:Site (N:=N),star (character k x)*character k y =
      if x=y then 1 else 0 := by
  simp_rw [character_symm _ x,character_symm _ y]
  rw [character_orthogonal]
  by_cases h:x=y
  · rw [if_pos h,if_pos h,inv_mul_cancel₀ (by exact pow_ne_zero _ (NeZero.ne _))]
  · simp [h]

def shiftedRead (q:Γ→Site (N:=N)) (phase f:Γ→ℂ) (k:Site (N:=N)):ℂ:=
  ∑' γ,character k (q γ)*(phase γ*f γ)

theorem actual_cover_periodize (q:Γ→Site (N:=N)) (phase f:Γ→ℂ)
    (hphase:∀ γ,‖phase γ‖=1) (hf:Summable (fun γ=>‖f γ‖)) (x:Site (N:=N)):
    ((N:ℂ)^4)⁻¹ * ∑ k:Site (N:=N),star (character k x)*shiftedRead q phase f k =
      ∑' γ,if q γ=x then phase γ*f γ else 0 := by
  classical
  let c:=((N:ℂ)^4)⁻¹
  let g:=fun (k:Site (N:=N)) γ=>star (character k x)*(character k (q γ)*(phase γ*f γ))
  have hg:∀ k,Summable (g k):=by
    intro k
    apply Summable.of_norm
    simpa [g,norm_mul,character_norm,hphase] using hf
  have h1(k:Site (N:=N)):star (character k x)*shiftedRead q phase f k=∑' γ,g k γ:=by
    unfold shiftedRead
    rw [tsum_mul_left]
  simp_rw [h1]
  rw [←Summable.tsum_finsetSum (fun k _=>hg k),←tsum_mul_left]
  congr 1
  funext γ
  change c*(∑ k:Site (N:=N),g k γ)=_
  have he: (∑ k:Site (N:=N),g k γ)=
      (∑ k:Site (N:=N),star (character k x)*character k (q γ))*(phase γ*f γ):=by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold g
    ring
  rw [he,←mul_assoc,show c*((∑ k:Site (N:=N),star (character k x)*character k (q γ)))=
    if x=q γ then 1 else 0 from character_read x (q γ)]
  by_cases h:x=q γ <;> simp [h,eq_comm]

end XuGap.ActualStationaryFreeGramPeriodize948
end
#print axioms XuGap.ActualStationaryFreeGramPeriodize948.character_read
#print axioms XuGap.ActualStationaryFreeGramPeriodize948.actual_cover_periodize
