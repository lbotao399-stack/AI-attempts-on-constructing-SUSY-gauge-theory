import ActualOldLocalGaugeStoredTransportCore432
import OriginalActualNativePathEdit948
import ActualOldNativeCurvatureAdjointCore432
import ActualOldNativePathWeakAdjoint432

/-! Pointwise original local axial edge estimate via the actual
signed Stokes suffix. Only local square anchors are tested.
The rectangle gauge uses true ordered positive lifted paths,
not a global weak assumption or a stochastic new reference. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup

theorem actualOldNativeFrobChordPhysical432(u:SU2):
    XuGap.ActualNativeNonabelianPathStokes948.chord u 1=Real.sqrt 2*chord u:=by
  unfold XuGap.ActualNativeNonabelianPathStokes948.chord
  rw [XuGap.ActualNativeNonabelianPathStokes948.frob_trace]
  rw [XuGap.ActualU1AdjointAlgebraU01.fund_one]
  have he:(fundamental u-1)ᴴ*(fundamental u-1)=
      (1:Mat2)+1-(fundamental u)ᴴ-fundamental u:=by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      XuGap.ActualNativeNonabelianPathStokes948.fundamental_star_mul,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul]
    abel
  rw [he]
  have ht:(Matrix.trace ((1:Mat2)+1-(fundamental u)ᴴ-fundamental u)).re=
      2*(2-traceReal (fundamental u)):=by
    simp [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_conjTranspose,Matrix.trace_one,traceReal]
    ring
  rw [ht,Real.sqrt_mul (by norm_num)]
  rfl

theorem actualOldNativeFrobChordRelBound432(u v:SU2):
    chord (u*v⁻¹)≤XuGap.ActualNativeNonabelianPathStokes948.chord u v:=by
  have h:=XuGap.ActualNativeNonabelianPathStokes948.chord_right u v v⁻¹
  rw [mul_inv_cancel,actualOldNativeFrobChordPhysical432] at h
  rw [←h]
  exact le_mul_of_one_le_left (by unfold chord;positivity)
    (Real.le_sqrt_of_sq_le (by norm_num))

theorem actualOldNativePositiveSuffixSquarePrice432 {n:ℕ}[NeZero n]
    (U:Config n)(x:Site n)(j:Fin 4)(p:List (Fin 4))(T:ℝ)(hT:0≤T)
    (hPlaquette:∀e∈actualRouteReads x (p.map Sum.inl),∀i:Fin 4,
      chord (plaquetteGroup U e.1 j i)≤T):
    signedSquarePrice U x (.inl j) (p.map Sum.inl)≤2*T*p.length:=by
  induction p generalizing x with
  | nil=>simp [signedSquarePrice]
  | cons i p ih=>
    simp only [List.map_cons,signedSquarePrice,List.length_cons,Nat.cast_add,Nat.cast_one]
    have h0:chord (plaquetteGroup U x j i)≤T:=hPlaquette (x,i) (by simp [actualRouteReads,stepStoredLink]) i
    have hF: squarePrice U x (.inl j) (.inl i)≤2*T:=by
      change ‖plaquette U x j i-1‖≤_
      have he:plaquette U x j i=fundamental (plaquetteGroup U x j i):=by
        simp [plaquette,plaquetteGroup,fund_mul,fund_inv,Matrix.mul_assoc,Matrix.star_eq_conjTranspose]
      rw [he]
      change XuGap.ActualNativeNonabelianPathStokes948.chord (plaquetteGroup U x j i) 1≤_
      rw [actualOldNativeFrobChordPhysical432]
      exact (mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) hT)
    have htail:∀e∈actualRouteReads (advance x i) (p.map Sum.inl),∀k:Fin 4,
        chord (plaquetteGroup U e.1 j k)≤T:=fun e he k=>hPlaquette e (by simp [actualRouteReads,stepEnd,he]) k
    have hh:=ih (advance x i) htail
    change squarePrice U x (.inl j) (.inl i)+signedSquarePrice U (advance x i) (.inl j) (p.map Sum.inl)≤_
    nlinarith only [hF,hh]

/-- True local axial ordered gauge with one common lower root:
p0 is the prefix through the j-axis block and p only the later
positive axis groups. At the neighboring site the exact original
axial path inserts the extra positive j step before this same suffix. -/
theorem actualOldNativeAxialEdgeWeakFromPlaquettes432 {n:ℕ}[NeZero n]
    (U:Config n)(g:Site n→SU2)(root x:Site n)(j:Fin 4)(p0:List Step)(p:List (Fin 4))
    (hx:endSigned root (p0++p.map Sum.inl)=x)
    (hg:g x=signedTransport U root (p0++p.map Sum.inl))
    (hg':g (advance x j)=signedTransport U root (p0++(.inl j)::p.map Sum.inl))
    (T:ℝ)(hT:0≤T)
    (hPlaquette:∀e∈actualRouteReads (endSigned root p0) (p.map Sum.inl),∀i:Fin 4,
      chord (plaquetteGroup U e.1 j i)≤T):
    chord (actualOldLocalGaugeField432 g U (x,j))≤2*T*p.length:=by
  rw [actualOldLocalGaugeField432,hg,hg']
  have h:=signedStokesChord U (endSigned root p0) (.inl j) (p.map Sum.inl)
  have he:XuGap.ActualNativeNonabelianPathStokes948.chord
      (signedTransport U root (p0++p.map Sum.inl)*U (x,j))
      (signedTransport U root (p0++(.inl j)::p.map Sum.inl))≤
      signedSquarePrice U (endSigned root p0) (.inl j) (p.map Sum.inl):=by
    rw [signedTransport_append,signedTransport_append,mul_assoc,
      XuGap.ActualNativeNonabelianPathStokes948.chord_left,
      XuGap.ActualNativeSignedPathStokes948.chord_symm]
    rw [←hx,endSigned_append]
    exact h
  exact (actualOldNativeFrobChordRelBound432 _ _).trans (he.trans
    (actualOldNativePositiveSuffixSquarePrice432 U (endSigned root p0) j p T hT hPlaquette))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAxialEdgeWeakFromPlaquettes432
