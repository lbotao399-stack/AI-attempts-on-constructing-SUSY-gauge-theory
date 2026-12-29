import XuGap.ActualStationaryRawHistoryRead944

/-! Raw history comparison with an explicit admissible observer class
closed under the TRUE local conditional readings. In particular the
finite original Haar marginal proof applies to integrable admitted
physical reads, not arbitrary functions by a totalized integral. -/
namespace XuGap.ActualStationaryRawHistoryAdmitted944
open XuGap.ActualStationaryRawHistoryRead944

theorem rawHistory_admitted (S:ℕ→Type*) (K:∀ j,(S j→ℂ)→S (j+1)→ℂ)
    (Adm:∀ j,(S j→ℂ)→Prop) (F:S 0→ℂ) (h0:Adm 0 F)
    (hstep:∀ j f,Adm j f→Adm (j+1) (K j f)) (N:ℕ):
    Adm N (rawHistory S K F N):=by
  induction N with
  | zero=>exact h0
  | succ j ih=>exact hstep j _ ih

theorem relatedRawHistory_admitted (S T:ℕ→Type*)
    (K:∀ j,(S j→ℂ)→S (j+1)→ℂ)
    (L:∀ j,(T j→ℂ)→T (j+1)→ℂ)
    (AdmS:∀ j,(S j→ℂ)→Prop) (AdmT:∀ j,(T j→ℂ)→Prop)
    (R:∀ j,S j→T j→Prop) (F:S 0→ℂ) (G:T 0→ℂ)
    (hS:AdmS 0 F) (hT:AdmT 0 G)
    (hSK:∀ j f,AdmS j f→AdmS (j+1) (K j f))
    (hTL:∀ j f,AdmT j f→AdmT (j+1) (L j f))
    (h0:∀ x y,R 0 x y→F x=G y)
    (hstep:∀ j (f:S j→ℂ) (g:T j→ℂ),AdmS j f→AdmT j g→
      (∀ x y,R j x y→f x=g y)→
      ∀ x y,R (j+1) x y→K j f x=L j g y)
    (N:ℕ) (x:S N) (y:T N) (hxy:R N x y):
    rawHistory S K F N x=rawHistory T L G N y:=by
  induction N with
  | zero=>exact h0 x y hxy
  | succ j ih=>
    exact hstep j _ _ (rawHistory_admitted S K AdmS F hS hSK j)
      (rawHistory_admitted T L AdmT G hT hTL j) ih x y hxy

end XuGap.ActualStationaryRawHistoryAdmitted944
#print axioms XuGap.ActualStationaryRawHistoryAdmitted944.rawHistory_admitted
#print axioms XuGap.ActualStationaryRawHistoryAdmitted944.relatedRawHistory_admitted
