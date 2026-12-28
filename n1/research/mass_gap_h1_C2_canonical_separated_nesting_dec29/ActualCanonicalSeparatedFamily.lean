import XuGap.ActualCanonicalSeparatedNested
noncomputable section
open Filter Topology
namespace XuGap
variable {H J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) {m:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
 (T:SeparatedFields J S.resolution.pieces m C b) (l:List J)
structure ActualCanonicalSeparatedFamily where
  U:ℕ→H→L[ℂ]H
  degree:ℕ
  const:ℝ
  nonneg:0≤const
  bound:∀ n,‖U n‖≤const*(2+(n:ℝ))^degree
  limit:∀ n,T.AtTimeZero l (S.resolution.input (n+1)) (U n)
def actualCanonicalSeparatedFamily (hC:0≤C) (hl:l.Nodup):ActualCanonicalSeparatedFamily S T l:=by
  let h:=SeparatedFields.bound (E:=fun _:Unit=>S.resolution.pieces) (fun _=>T) hC l hl
  let p:=Classical.choose h
  let h1:=Classical.choose_spec h
  let K:=Classical.choose h1
  let h2:=Classical.choose_spec h1
  let U (n:ℕ):H→L[ℂ]H:=Classical.choose (h2.2 () (n+1) (S.resolution.input (n+1)))
  let hU (n:ℕ):=Classical.choose_spec (h2.2 () (n+1) (S.resolution.input (n+1)))
  refine ⟨U,p,K,h2.1,?_,fun n=>T.zero_of_tail l _ _ _ (hU n).2⟩
  intro n
  have hbound:‖U n‖≤K*(1+((n+1:ℕ):ℝ))^p:=(hU n).1
  have he:(1+((n+1:ℕ):ℝ))=2+(n:ℝ):=by push_cast;ring
  rwa [he] at hbound
variable (W:ActualCanonicalSeparatedFamily S T l)
theorem ActualCanonicalSeparatedFamily.nested (n k:ℕ) (hn:n≤k):
    S.cut (n+1:ℕ)*W.U k*S.cut (n+1:ℕ)=W.U n:=
  actualCanonicalSeparated_nested S T l W.U W.limit n k hn
theorem ActualCanonicalSeparatedFamily.compressed (n:ℕ):
    S.cut (n+1:ℕ)*W.U n*S.cut (n+1:ℕ)=W.U n:=W.nested S T l n n le_rfl
#print axioms XuGap.actualCanonicalSeparatedFamily
#print axioms XuGap.ActualCanonicalSeparatedFamily.nested
#print axioms XuGap.ActualCanonicalSeparatedFamily.compressed
end XuGap
