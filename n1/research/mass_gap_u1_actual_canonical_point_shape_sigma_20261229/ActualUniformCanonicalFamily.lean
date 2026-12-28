import XuGap.ActualCanonicalSeparatedFamily
import XuGap.ActualPullbackSeparatedPoint
noncomputable section
namespace XuGap
section
variable {D D' H J:Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup D'] [Module ℂ D']
 [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {E:EnergyPieces D' H} {m:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
theorem actualPullbackWordRead (e:D≃ₗ[ℂ]D') (T:SeparatedFields J E m C b)
    (f:TimeTest) (l:List J) (q:ℝ) {n:ℕ} (a:EnergyInput E n) (v:H):
    (actualPullbackEnergyPieces e E).read n ((actualPullbackSeparatedFields e E T).word f l q
      ((actualPullbackEnergyInput e E a).includeBand v))=E.read n (T.word f l q (a.includeBand v)):=by
  rw [actualPullbackEnergyPieces_read,actualPullbackSeparatedWord,actualPullbackCore_apply]
  change E.read n (T.word f l q (e (e.symm (a.includeBand v))))=_
  rw [e.apply_symm_apply]
end
section
variable {H J I:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:I→JointSpectrum H) {m:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
 (T:∀ i:I,SeparatedFields J (S i).resolution.pieces m C b) (l:List J)
structure ActualUniformCanonicalFamily where
  degree:ℕ
  const:ℝ
  nonneg:0≤const
  U:I→ℕ→H→L[ℂ]H
  bound:∀ i n,‖U i n‖≤const*(2+(n:ℝ))^degree
  limit:∀ i n,(T i).AtTimeZero l ((S i).resolution.input (n+1)) (U i n)
def actualUniformCanonicalFamily {D:Type*} [AddCommGroup D] [Module ℂ D]
    (e:∀ i:I,D≃ₗ[ℂ](S i).resolution.smooth) (hC:0≤C) (hl:l.Nodup):ActualUniformCanonicalFamily S T l:=by
  let Ep (i:I):EnergyPieces D H:=actualPullbackEnergyPieces (e i) (S i).resolution.pieces
  let Tp (i:I):SeparatedFields J (Ep i) m C b:=actualPullbackSeparatedFields (e i) (S i).resolution.pieces (T i)
  let ap (i:I) (n:ℕ):EnergyInput (Ep i) (n+1):=actualPullbackEnergyInput (e i) _ ((S i).resolution.input (n+1))
  let h:=SeparatedFields.bound (E:=Ep) Tp hC l hl
  let p:=Classical.choose h
  let h1:=Classical.choose_spec h
  let K:=Classical.choose h1
  let h2:=Classical.choose_spec h1
  let U (i:I) (n:ℕ):H→L[ℂ]H:=Classical.choose (h2.2 i (n+1) (ap i n))
  let hU (i:I) (n:ℕ):=Classical.choose_spec (h2.2 i (n+1) (ap i n))
  refine ⟨p,K,h2.1,U,?_,?_⟩
  · intro i n
    have hbound:‖U i n‖≤K*(1+((n+1:ℕ):ℝ))^p:=(hU i n).1
    have he:(1+((n+1:ℕ):ℝ))=2+(n:ℝ):=by push_cast;ring
    rwa [he] at hbound
  · intro i n
    apply (T i).zero_of_tail l _ _ (K*(1+((n+1:ℕ):ℝ))^p)
    intro k v
    have hv:‖(Ep i).read (n+1) ((Tp i).word timeLow l (2^(k+firstShell (n+1)))
      ((ap i n).includeBand v))-U i n v‖ ≤ _ :=(hU i n).2 k v
    unfold Ep Tp ap at hv
    rwa [actualPullbackWordRead] at hv
variable (W:ActualUniformCanonicalFamily S T l)
def ActualUniformCanonicalFamily.at (i:I):ActualCanonicalSeparatedFamily (S i) (T i) l:=
  ⟨W.U i,W.degree,W.const,W.nonneg,W.bound i,W.limit i⟩
omit [CompleteSpace H] in
theorem ActualUniformCanonicalFamily.at_unique (i:I) (V:ActualCanonicalSeparatedFamily (S i) (T i) l)
    (n:ℕ):(W.at S T l i).U n=V.U n:=
  (T i).zero_unique ((W.at S T l i).limit n) (V.limit n)
#print axioms XuGap.actualPullbackWordRead
#print axioms XuGap.actualUniformCanonicalFamily
#print axioms XuGap.ActualUniformCanonicalFamily.at
#print axioms XuGap.ActualUniformCanonicalFamily.at_unique
end
end XuGap
