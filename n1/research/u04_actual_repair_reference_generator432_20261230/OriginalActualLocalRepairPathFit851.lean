import OriginalActualRepairPathCompatibility851
import OriginalActualNativePathEdit948
import Mathlib.Tactic

/-! Actual local repair comparison uses only the positive plaquette
labels hit by a genuine signed route edit. No global weak U hypothesis.
These are proof-only plaquettes, not added numerical kernel reads. -/
namespace XuGap.ActualLocalRepairPathFit851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualNativePathEdit948
open scoped Matrix BigOperators
noncomputable section
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup
variable {n:ℕ}[NeZero n]

abbrev FaceLabel (n:ℕ):=Site n×Fin 4×Fin 4

def squareLabel (x:Site n):Step→Step→FaceLabel n
  | .inl j,.inl i=>(x,j,i)
  | .inr j,.inl i=>(retreat x j,j,i)
  | .inl j,.inr i=>(retreat x i,j,i)
  | .inr j,.inr i=>(retreat (retreat x j) i,j,i)

def facePrice (U:Config n)(f:FaceLabel n):ℝ:=‖plaquette U f.1 f.2.1 f.2.2-1‖

theorem squarePriceLabel (U:Config n)(x:Site n)(s t:Step):
    squarePrice U x s t=facePrice U (squareLabel x s t):=by
  cases s <;> cases t <;> rfl

def editFaces (x:Site n){p q:List Step}:Edit p q→List (FaceLabel n)
  | .swap a _ s t=>[squareLabel (endSigned x a) s t]
  | .cancel _ _ _=>[]
  | .insert _ _ _=>[]

def chainFaces (x:Site n){p q:List Step}:Chain p q→List (FaceLabel n)
  | .nil _=>[]
  | .cons e t=>editFaces x e++chainFaces x t

theorem editPriceSum (U:Config n)(x:Site n){p q:List Step}(e:Edit p q):
    editPrice U x e=((editFaces x e).map (facePrice U)).sum:=by
  cases e <;> simp [editPrice,editFaces,squarePriceLabel]

theorem chainPriceSum (U:Config n)(x:Site n){p q:List Step}(t:Chain p q):
    chainPrice U x t=((chainFaces x t).map (facePrice U)).sum:=by
  induction t with
  | nil p=>rfl
  | cons e t ih=>simp only [chainPrice,chainFaces,List.map_append,List.sum_append,editPriceSum,ih]

theorem chainFacesCount (x:Site n){p q:List Step}(t:Chain p q):
    (chainFaces x t).length=chainSwaps t:=by
  induction t with
  | nil p=>rfl
  | cons e t ih=>cases e <;> simp [chainFaces,chainSwaps,editFaces,editSwaps,ih,Nat.add_comm]

theorem frobNativeGroupPrice (u:SU2):
    ‖fundamental u-1‖≤2*ActualNativeCurvatureChord851.chord u:=by
  have h:=ActualNativeNonabelianPathStokes948.frob_trace ((1:Mat2)-fundamental u)
  rw [←Matrix.star_eq_conjTranspose,ActualU1GaugeAdmissionU01.fundamental_chord_matrix] at h
  rw [norm_sub_rev] at h
  rw [h]
  have h0:=ActualNativeCurvatureChord851.chord_sq u
  have hpos:0≤ActualNativeCurvatureChord851.chord u:=Real.sqrt_nonneg _
  have htrace:=ActualNativeCurvatureChord851.traceReal_eq u
  have ht:0≤2-traceReal (fundamental u):=sub_nonneg.mpr (fundamental_trace_le u)
  have hreal:((Matrix.trace (((2-traceReal (fundamental u):ℝ):ℂ) • (1:Mat2))).re)=2*(2-traceReal (fundamental u)):=by
    simp [Matrix.trace]
    ring
  rw [hreal]
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity,by nlinarith only [h0,htrace,ht]⟩

theorem actualFacePriceNative (U:Config n)(f:FaceLabel n):
    facePrice U f≤2*ActualNativeCurvatureChord851.chord (plaquetteGroup U f.1 f.2.1 f.2.2):=by
  unfold facePrice
  rw [←plaquette_group_matrix]
  exact frobNativeGroupPrice _

theorem localChainPrice (U:Config n)(x:Site n){p q:List Step}(t:Chain p q)(d:ℝ)
    (h:∀f∈chainFaces x t,ActualNativeCurvatureChord851.chord (plaquetteGroup U f.1 f.2.1 f.2.2)≤d):
    ActualNativeCurvatureChord851.chord (signedTransport U x p*(signedTransport U x q)⁻¹)≤2*(chainSwaps t:ℝ)*d:=by
  apply (ActualNativeGroupedPathPrice851.normalizedLeFrob _ _).trans
  apply (chainChord U x t).trans
  rw [chainPriceSum,←chainFacesCount x t]
  have hh:∀f∈chainFaces x t,facePrice U f≤2*d:=by
    intro f hf
    exact (actualFacePriceNative U f).trans (mul_le_mul_of_nonneg_left (h f hf) (by norm_num))
  have aux (L:List (FaceLabel n))(hL:∀f∈L,facePrice U f≤2*d) :
      (L.map (facePrice U)).sum≤(L.length:ℝ)*(2*d):=by
    induction L with
    | nil=>simp
    | cons a l ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      have ha:=hL a (List.mem_cons_self)
      have hb:=ih (fun f hf=>hL f (List.mem_cons_of_mem _ hf))
      linarith
  have hs:=aux _ hh
  linarith

end
end XuGap.ActualLocalRepairPathFit851
#print axioms XuGap.ActualLocalRepairPathFit851.chainPriceSum
#print axioms XuGap.ActualLocalRepairPathFit851.chainFacesCount
#print axioms XuGap.ActualLocalRepairPathFit851.localChainPrice
