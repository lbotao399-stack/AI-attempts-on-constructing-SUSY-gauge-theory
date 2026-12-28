import Mathlib
namespace XuGap.ActualMagneticGraphProjector
noncomputable section
open scoped Matrix
variable {I:Type*} [Fintype I] [DecidableEq I]
abbrev Mat := Matrix I I ℂ
variable (H G:Matrix I I ℂ)

def graphC : Matrix I I ℂ := (1-H)*G*H

theorem graphC_left (hh:H*H=H) : H*graphC H G=0 := by
  unfold graphC
  rw [←mul_assoc,←mul_assoc,mul_sub,mul_one,hh,sub_self,zero_mul,zero_mul]

theorem graphC_right (hh:H*H=H) : graphC H G*H=graphC H G := by
  unfold graphC
  rw [mul_assoc _ H H,hh]

theorem graph_projection (C N:Matrix I I ℂ) (hh:H*H=H) (hH:Hᴴ=H)
    (hc:H*C=0) (ch:C*H=C)
    (hl:(1+Cᴴ*C)*N=1) (hr:N*(1+Cᴴ*C)=1) :
    let B:=H+C
    let F:=B*N*Bᴴ
    Fᴴ=F ∧ F*F=F ∧ F*B=B := by
  dsimp
  have hc' : Cᴴ*H=0 := by simpa [Matrix.conjTranspose_mul,hH] using congrArg Matrix.conjTranspose hc
  have ch' : H*Cᴴ=Cᴴ := by simpa [Matrix.conjTranspose_mul,hH] using congrArg Matrix.conjTranspose ch
  have hn : Nᴴ=N := by
    have h : Nᴴ*(1+Cᴴ*C)=1 := by simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hl
    calc
      Nᴴ=Nᴴ*1:=by simp
      _=Nᴴ*((1+Cᴴ*C)*N):=by rw [hl]
      _=N:=by rw [←mul_assoc,h,one_mul]
  have hBB : (H+C)ᴴ*(H+C)=H+Cᴴ*C := by
    rw [Matrix.conjTranspose_add,hH,add_mul,mul_add,mul_add,hh,hc,hc',add_zero,zero_add]
  have hE : (1+Cᴴ*C)*(1-H)=1-H := by
    have he : (Cᴴ*C)*H=Cᴴ*C := by rw [mul_assoc,ch]
    calc
      _=(1-H)+Cᴴ*C-(Cᴴ*C)*H := by noncomm_ring
      _=_:=by rw [he,add_sub_cancel_right]
  have hN : N*(1-H)=1-H := by
    calc
      N*(1-H)=N*((1+Cᴴ*C)*(1-H)):=by rw [hE]
      _=1-H:=by rw [←mul_assoc,hr,one_mul]
  have hBH : (H+C)*(1-H)=0 := by
    calc
      _=H+C-H*H-C*H:=by noncomm_ring
      _=0:=by rw [hh,ch]; abel
  have hFB : (H+C)*N*(H+C)ᴴ*(H+C)=H+C := by
    rw [mul_assoc ((H+C)*N),hBB]
    calc
      _=(H+C)*N*((1+Cᴴ*C)-(1-H)):=by congr 1; abel
      _=(H+C)*1-(H+C)*(1-H):=by rw [mul_sub,mul_assoc _ N,mul_assoc _ N,hr,hN]
      _=_:=by simp [hBH]
  refine ⟨?_,?_,hFB⟩
  · simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hn,mul_assoc]
  · rw [←mul_assoc _ ((H+C)*N) ((H+C)ᴴ),←mul_assoc _ (H+C) N,hFB]

theorem graph_projection_difference (C N:Matrix I I ℂ) (hh:H*H=H) (hH:Hᴴ=H)
    (ch:C*H=C) :
    (H+C)*N*(H+C)ᴴ-H=C+Cᴴ+C*Cᴴ+(H+C)*(N-1)*(H+C)ᴴ := by
  have ch' : H*Cᴴ=Cᴴ := by simpa [Matrix.conjTranspose_mul,hH] using congrArg Matrix.conjTranspose ch
  rw [Matrix.conjTranspose_add,hH]
  calc
    _=(H+C)*(N-1)*(H+Cᴴ)+(H*H+H*Cᴴ+C*H+C*Cᴴ)-H := by noncomm_ring
    _=_:=by rw [hh,ch',ch]; abel

/-- Both image inclusions as actual matrix factorizations. -/
theorem graph_projection_image (C N:Matrix I I ℂ) (hh:H*H=H) (hH:Hᴴ=H)
    (hc:H*C=0) (ch:C*H=C)
    (hl:(1+Cᴴ*C)*N=1) (hr:N*(1+Cᴴ*C)=1) :
    let B:=H+C
    let F:=B*N*Bᴴ
    ∃ X Y:Matrix I I ℂ, F=B*X ∧ B=F*Y := by
  dsimp
  exact ⟨N*(H+C)ᴴ,H+C,by rw [mul_assoc],(graph_projection H C N hh hH hc ch hl hr).2.2.symm⟩

#print axioms graph_projection_image
#print axioms graphC_left
#print axioms graphC_right
#print axioms graph_projection
#print axioms graph_projection_difference
end
end XuGap.ActualMagneticGraphProjector
