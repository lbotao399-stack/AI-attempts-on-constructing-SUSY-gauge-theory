import XuGap.NativeGWPairEigenspace947
namespace XuGap.NativeGWActualProjection947
noncomputable section
open XuGap.NativeGWPairEigenspace947
variable {P Q:Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]

def blockA (F:P×Q→ₗ[ℂ]P×Q):P→ₗ[ℂ]P:=
  (LinearMap.fst ℂ P Q).comp (F.comp (LinearMap.inl ℂ P Q))
def blockB (F:P×Q→ₗ[ℂ]P×Q):Q→ₗ[ℂ]P:=
  (LinearMap.fst ℂ P Q).comp (F.comp (LinearMap.inr ℂ P Q))
def blockC (F:P×Q→ₗ[ℂ]P×Q):P→ₗ[ℂ]Q:=
  (LinearMap.snd ℂ P Q).comp (F.comp (LinearMap.inl ℂ P Q))
def blockD (F:P×Q→ₗ[ℂ]P×Q):Q→ₗ[ℂ]Q:=
  (LinearMap.snd ℂ P Q).comp (F.comp (LinearMap.inr ℂ P Q))

theorem block_apply (F:P×Q→ₗ[ℂ]P×Q) (u:P) (v:Q):
    F (u,v)= (blockA F u+blockB F v,blockC F u+blockD F v):=by
  have he:F (u,v)=F (u,0)+F (0,v):=by rw [←map_add]; simp
  rw [he]
  rfl

theorem idempotent_inl_blocks (F:P×Q→ₗ[ℂ]P×Q) (hF:∀ w,F (F w)=F w) (u:P):
    blockB F (blockC F u)=blockA F u-blockA F (blockA F u) ∧
      blockC F (blockA F u)=blockC F u-blockD F (blockC F u):=by
  have h:=hF (u,0)
  have hi:F (u,0)=(blockA F u,blockC F u):=by rw [block_apply];simp
  rw [hi,block_apply] at h
  have h':blockA F (blockA F u)+blockB F (blockC F u)=blockA F u:=congrArg Prod.fst h
  have h'':blockC F (blockA F u)+blockD F (blockC F u)=blockC F u:=congrArg Prod.snd h
  constructor
  · calc
      _=(blockA F (blockA F u)+blockB F (blockC F u))-blockA F (blockA F u):=by abel
      _=_:=by rw [h']
  · calc
      _=(blockC F (blockA F u)+blockD F (blockC F u))-blockD F (blockC F u):=by abel
      _=_:=by rw [h'']

theorem idempotent_inr_blocks (F:P×Q→ₗ[ℂ]P×Q) (hF:∀ w,F (F w)=F w) (v:Q):
    blockC F (blockB F v)=blockD F v-blockD F (blockD F v) ∧
      blockA F (blockB F v)=blockB F v-blockB F (blockD F v):=by
  have h:=hF (0,v)
  have hi:F (0,v)=(blockB F v,blockD F v):=by rw [block_apply];simp
  rw [hi,block_apply] at h
  have h':blockA F (blockB F v)+blockB F (blockD F v)=blockB F v:=congrArg Prod.fst h
  have h'':blockC F (blockB F v)+blockD F (blockD F v)=blockD F v:=congrArg Prod.snd h
  constructor
  · calc
      _=(blockC F (blockB F v)+blockD F (blockD F v))-blockD F (blockD F v):=by abel
      _=_:=by rw [h'']
  · calc
      _=(blockA F (blockB F v)+blockB F (blockD F v))-blockB F (blockD F v):=by abel
      _=_:=by rw [h']

/-- Direct eigenspace pairing from actual idempotent F, with no
assumed separate block equations. Used with the true orthogonal
occupied stationary projection of Band (2). -/
def actualPair (F:P×Q→ₗ[ℂ]P×Q) (hF:∀ w,F (F w)=F w)
    (lam:ℂ) (h0:lam≠0) (h1:lam≠1):
    eig (blockA F) lam ≃ₗ[ℂ]eig (LinearMap.id-blockD F) lam:=
  pairEquiv (blockA F) (blockB F) (blockC F) (blockD F)
    (fun u=>(idempotent_inl_blocks F hF u).1)
    (fun v=>(idempotent_inr_blocks F hF v).1)
    (fun u=>(idempotent_inl_blocks F hF u).2)
    (fun v=>(idempotent_inr_blocks F hF v).2)
    lam h0 h1

end
end XuGap.NativeGWActualProjection947
#print axioms XuGap.NativeGWActualProjection947.block_apply
#print axioms XuGap.NativeGWActualProjection947.idempotent_inl_blocks
#print axioms XuGap.NativeGWActualProjection947.idempotent_inr_blocks
#print axioms XuGap.NativeGWActualProjection947.actualPair
