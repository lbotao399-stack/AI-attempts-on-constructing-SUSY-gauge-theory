import ActualOldSignedRatioLiteralArbitraryChainMove432

/-! Literal original actual full color-fiber Mayer subset
sum, not an arbitrary dense substitute. Its exponent is
the original ratioExponent at every original numbered
color resolution (actual endpoint active and full
intermediate list). Signed covariance after full summing
follows from exact native full block chain and endpoint
vectors. Actual all-subset candidate support/owner/guard/
Gamma grouping remains to be supplied before original graph.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
  XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedComponentIntegrated851
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {N:ℕ+}{I I':Type}[Fintype I][DecidableEq I][Fintype I'][DecidableEq I']
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
local notation "Color" l=>ActualOldRatioFullColorResolution432 l
variable (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(Ubar:Config N.val)
local notation "P"=>actualOldPhysicalSignedCoordinateO432 cut h Ubar
local notation "p"=>actualOldSignedNativeStoredEquiv432 cut h
local notation "R" e=>actualOldSignedStoredColorBlock432 cut h Ubar e
variable (A A':Matrix Col Col ℝ)(O O':NativeWindowRoster Col)(src src':Col→ℝ)
local notation "E"=>A*actualSymCovariance A O-1
local notation "E'"=>A'*actualSymCovariance A' O'-1
variable (loc:I↪Col)(loc':I'↪Col)
variable (hColor:∀i:I,∀c:Fin 3,∃j:I,loc j=((loc i).1,c))
variable (hColor':∀i:I',∀c:Fin 3,∃j:I',loc' j=((loc' i).1,c))
variable (z:I→ℝ)(z':I'→ℝ)(g:ℝ)
local notation "zBlock" i=>actualOldRatioEndpointBlockValue432 loc hColor z i
local notation "zBlock'" i=>actualOldRatioEndpointBlockValue432 loc' hColor' z' i
variable (hA:A'=P*A*P.transpose)(hE:E'=P*E*P.transpose)

theorem actualOldSignedRatioOrderedBlockBilinear432
    (Q:Matrix (Fin 3) (Fin 3) ℝ)(e f:Link N.val)(u v:Fin 3→ℝ):
    dotProduct (R e*ᵥu) ((R e*Q*(R f).transpose)*ᵥ(R f*ᵥv))=
      dotProduct u (Q*ᵥv):=by
  have he:(R e*Q*(R f).transpose)*ᵥ(R f*ᵥv)=R e*ᵥ(Q*ᵥv):=by
    simp [←Matrix.mulVec_mulVec,Matrix.mul_assoc,←Matrix.mul_assoc (R f).transpose (R f),
      actualOldSignedStoredColorBlockL432 cut h Ubar f]
  rw [he]
  exact actualOldPhysicalRatioLinearColorSum432 (R e)
    (actualOldSignedStoredColorBlockL432 cut h Ubar e) u (Q*ᵥv)

/-- Actual old and new original complete-color exponent sums use
their own original endpoint subtypes and arbitrary literal
ordered rest lists. Exact matching physical link list and
whole block Z transport, not per-spin coordinate permutation. -/
theorem actualOldSignedRatioOriginalFullColorExponentMove432
    (β:ℂ)(i j:I)(x:Col)(l:List Col)
    (i' j':I')(x':Col)(l':List Col)
    (hi:p(loc' i').1=(loc i).1)(hj:p(loc' j').1=(loc j).1)
    (hx:p x'.1=x.1)(hl:(l'.map Prod.fst).map p=l.map Prod.fst)
    (hzi:zBlock' i'=R (loc' i').1*ᵥzBlock i)
    (hzj:zBlock' j'=R (loc' j').1*ᵥzBlock j):
    (∑c:Color l',ratioExponent A' O' src' β g loc' z'
      (actualOldRatioQuadraticColorVariant432 loc' hColor' i' j' x' l' c))=
    (∑c:Color l,ratioExponent A O src β g loc z
      (actualOldRatioQuadraticColorVariant432 loc hColor i j x l c)):=by
  rw [actualOldRatioOriginalCompleteColorExponentSum432 loc' hColor' A' O' src' β g z' i' j' x' l',
    actualOldRatioOriginalCompleteColorExponentSum432 loc hColor A O src β g z i j x l]
  rw [actualOldSignedRatioLiteralChainMatrixMove432 cut h Ubar A A' E E' hA hE,
    hzi,hzj]
  simp only [List.map_cons]
  rw [hi,hj,hx,hl,actualOldSignedRatioOrderedBlockBilinear432 cut h Ubar]

/-- Complete nonempty subsets of the actual original
color fiber, not just a list of sums of matrix entries. -/
def actualOldRatioOriginalFullFiberMayer432 {J:Type}[Fintype J][DecidableEq J]
    (Q:Matrix Col Col ℝ)(W:NativeWindowRoster Col)(s:Col→ℝ)
    (β:ℂ)(u:ℝ)(emb:J↪Col)(allColor:∀i:J,∀c:Fin 3,∃j:J,emb j=((emb i).1,c))
    (v:J→ℝ)(i j:J)(x:Col)(l:List Col):ℂ:=
  actualOldNonemptyMayerSubset432 (Finset.univ:Finset (Color l))
    (fun c=>Complex.exp (ratioExponent Q W s β u emb v
      (actualOldRatioQuadraticColorVariant432 emb allColor i j x l c))-1)

theorem actualOldSignedRatioOriginalFullFiberMayerMove432
    (β:ℂ)(i j:I)(x:Col)(l:List Col)
    (i' j':I')(x':Col)(l':List Col)
    (hi:p(loc' i').1=(loc i).1)(hj:p(loc' j').1=(loc j).1)
    (hx:p x'.1=x.1)(hl:(l'.map Prod.fst).map p=l.map Prod.fst)
    (hzi:zBlock' i'=R (loc' i').1*ᵥzBlock i)
    (hzj:zBlock' j'=R (loc' j').1*ᵥzBlock j):
    actualOldRatioOriginalFullFiberMayer432 A' O' src' β g loc' hColor' z' i' j' x' l'=
      actualOldRatioOriginalFullFiberMayer432 A O src β g loc hColor z i j x l:=by
  unfold actualOldRatioOriginalFullFiberMayer432
  rw [actualOldMayerNonemptyExpEq432,actualOldMayerNonemptyExpEq432,
    actualOldSignedRatioOriginalFullColorExponentMove432 cut h Ubar A A' O O' src src'
      loc loc' hColor hColor' z z' g hA hE β i j x l i' j' x' l' hi hj hx hl hzi hzj]

/-- Conjugate trial β on the true anti-linear transformation.
Original scalar coefficients are real except the same
multiplicative β. No alternate Gaussian density. -/
theorem actualOldRatioOriginalQuadraticExponentConj432(Q:Matrix Col Col ℝ)(W:NativeWindowRoster Col)
    (s:Col→ℝ)(β:ℂ)(emb:I↪Col)(u:I→ℝ)(q:RatioLabel Col I):
    ratioExponent Q W s (star β) g emb u q=star(ratioExponent Q W s β g emb u q):=by
  cases q <;> simp [ratioExponent,ratioCoefficient,ratioEndpoints,map_mul,map_div₀,map_neg,map_pow,
    Complex.conj_ofReal]

theorem actualOldSignedRatioOriginalFullFiberMayerAnti432
    (β:ℂ)(i j:I)(x:Col)(l:List Col)
    (i' j':I')(x':Col)(l':List Col)
    (hi:p(loc' i').1=(loc i).1)(hj:p(loc' j').1=(loc j).1)
    (hx:p x'.1=x.1)(hl:(l'.map Prod.fst).map p=l.map Prod.fst)
    (hzi:zBlock' i'=R (loc' i').1*ᵥzBlock i)
    (hzj:zBlock' j'=R (loc' j').1*ᵥzBlock j):
    actualOldRatioOriginalFullFiberMayer432 A' O' src' (star β) g loc' hColor' z' i' j' x' l'=
      star(actualOldRatioOriginalFullFiberMayer432 A O src β g loc hColor z i j x l):=by
  rw [←actualOldSignedRatioOriginalFullFiberMayerMove432 cut h Ubar A A' O O' src src'
      loc loc' hColor hColor' z z' g hA hE β i j x l i' j' x' l' hi hj hx hl hzi hzj]
  unfold actualOldRatioOriginalFullFiberMayer432
  rw [actualOldMayerNonemptyExpEq432,actualOldMayerNonemptyExpEq432]
  simp [actualOldRatioOriginalQuadraticExponentConj432,←map_sum,←Complex.exp_conj,map_sub]

end
end Step17Source.Occupied.Marked
