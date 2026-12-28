import XuGap.ActualRapidBlockConvergence
import XuGap.FieldClosure
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (R:UnitResolution H) (D:ℕ→ℕ→H→L[ℂ] H)
 (hL:∀ j k,R.band j*D j k=D j k)
 (hRows:∀ p:ℕ,∃ C:ℝ,∃ m:ℕ,0≤C∧∀ j k:ℕ,(1+(j:ℝ))^p*‖D j k‖≤C*(1+(k:ℝ))^m)
 (A:CoreField R.smooth)
 (hread:∀ j k:ℕ,∀ u v:H,⟪u,D j k v⟫_ℂ=
      ⟪R.band j u,(A.act ⟨R.band k v,R.band_smooth k v⟩:H)⟫_ℂ)
 (hHerm:∀ j (u v:H),⟪R.band j u,v⟫_ℂ=⟪u,R.band j v⟫_ℂ)
include hL hRows hread hHerm in
theorem actualBlockMap_eq_physical :
    (actualRapidBandMapOfBlocks R D hL hRows).linear R=A.act:=by
  let B:=actualRapidBandMapOfBlocks R D hL hRows
  apply LinearMap.ext
  intro v
  have hEq (j:ℕ):R.band j (B.value R v)=R.band j (A.act v):=by
    apply ext_inner_left ℂ
    intro u
    let U:R.smooth:=⟨R.band j u,R.band_smooth j u⟩
    have he (k:ℕ):⟪u,D j k (R.band k v)⟫_ℂ=⟪(A.back U:H),R.band k v⟫_ℂ:=by
      rw [hread]
      have hd:⟨R.band k (R.band k v),R.band_smooth k (R.band k v)⟩ =
          (⟨R.band k v,R.band_smooth k v⟩:R.smooth):=by apply Subtype.ext;change R.band k (R.band k v)=R.band k v;rw [R.diagonal,if_pos rfl]
      rw [hd]
      exact (A.reverse.formal U ⟨R.band k v,R.band_smooth k v⟩).symm
    have hleft:Tendsto (fun n=>∑ k∈Finset.range n,⟪u,D j k (R.band k v)⟫_ℂ) atTop
        (𝓝 ⟪u,R.band j (B.value R v)⟫_ℂ):=by
      have hh:=((R.band j).continuous.tendsto _).comp (B.value_tendsto R v)
      have hh':=(tendsto_const_nhds (x:=u)).inner hh (𝕜:=ℂ)
      refine hh'.congr ?_
      intro n
      simp only [Function.comp_apply,map_sum,inner_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [show B.column k=actualBlockColumn D k from rfl,actualBlockColumn_slice R D hL hRows]
    have hright:Tendsto (fun n=>∑ k∈Finset.range n,⟪u,D j k (R.band k v)⟫_ℂ) atTop
        (𝓝 ⟪u,R.band j (A.act v)⟫_ℂ):=by
      simp_rw [he]
      rw [←hHerm]
      change Tendsto (fun n=>∑ k∈Finset.range n,⟪(A.back U:H),R.band k v⟫_ℂ) atTop
        (𝓝 ⟪(U:H),(A.act v:H)⟫_ℂ)
      have h:=A.reverse.formal U v
      change ⟪(A.back U:H),(v:H)⟫_ℂ=⟪(U:H),(A.act v:H)⟫_ℂ at h
      rw [←h]
      simp_rw [←inner_sum]
      exact tendsto_const_nhds.inner (R.exhaustive v)
    exact tendsto_nhds_unique hleft hright
  apply sub_eq_zero.mp
  apply R.pieces.sep
  intro j
  rw [map_sub,sub_eq_zero]
  exact hEq j
#print axioms XuGap.actualBlockMap_eq_physical
end XuGap
