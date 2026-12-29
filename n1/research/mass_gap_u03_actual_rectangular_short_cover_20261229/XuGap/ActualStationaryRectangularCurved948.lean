import XuGap.ActualStationaryRectangularRows948
import XuGap.ActualStationaryCurvedGramInverse948

/-! Original Curvature (4)–(6), same rectangular two Grams.
The covariantized free resolvent is used only as a Neumann seed.
Each generated inverse is evaluated on the literal same A=R Pbar.
No independent choice of K,T. -/
noncomputable section
namespace XuGap.ActualStationaryRectangularCurved948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryRectangularCompression948 XuGap.ActualStationaryRectangularRows948
open XuGap.ActualStationaryCurvedGramInverse948 XuGap.ActualStationaryWeightedGramProduct948
variable {I J:Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem literal_grams (R:Matrix J I ℂ) (P:Matrix I I ℂ)
    (hP:P.IsHermitian) (hPP:P*P=P):
    leftGram (R*P)=R*P*Rᴴ ∧ rightGram (R*P) P=P*Rᴴ*R*P+1-P:=by
  unfold leftGram rightGram
  rw [Matrix.conjTranspose_mul,show Pᴴ=P from hP]
  constructor
  · calc
      _=R*(P*P)*Rᴴ:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [hPP]
  · simp only [Matrix.mul_assoc]

theorem actual_same_curved_rows
    (R:Matrix J I ℂ) (P:Matrix I I ℂ)
    (hP:P.IsHermitian) (hPP:P*P=P)
    (dI:I→I→ℝ) (dJ:J→J→ℝ) (a b:ℝ) (ha:0≤a) (hba:b<a)
    (hdi:∀ i j,0≤dI i j) (h0i:∀ i,dI i i=0) (hti:∀ i j k,dI i k≤dI i j+dI j k)
    (hdj:∀ i j,0≤dJ i j) (h0j:∀ i,dJ i i=0) (htj:∀ i j k,dJ i k≤dJ i j+dJ j k)
    (Qseed:Matrix J J ℂ) (Qseed':Matrix I I ℂ) (q C:ℝ)
    (hq:0≤q) (hq1:q<1) (hC:0≤C)
    (hQ:bound (pure dJ a) Qseed C)
    (hQ':bound (pure dI a) Qseed' C)
    (hE:bound (pure dJ a) (1-leftGram (R*P)*Qseed) q)
    (hE':bound (pure dI a) (1-rightGram (R*P) P*Qseed') q):
    let Q:=curvedInverse (leftGram (R*P)) Qseed
    let Q':=curvedInverse (rightGram (R*P) P) Qseed'
    let L:=compressedInverse (R*P) Q
    P*L=L ∧ (R*P)*L=1 ∧ L*(R*P)=P ∧
      bound (pure dJ a) Q (C/(1-q)) ∧ bound (pure dI a) Q' (C/(1-q)) ∧
      bound (pure dJ a) (Q-Qseed) (C*q/(1-q)) ∧
      bound (pure dI a) (Q'-Qseed') (C*q/(1-q)) :=by
  obtain ⟨hR,hL,hB,hD,_⟩:=actual_curved_inverse dJ a b ha hba hdj h0j htj _ Qseed q C hq hq1 hC hQ hE
  obtain ⟨hR',hL',hB',hD',_⟩:=actual_curved_inverse dI a b ha hba hdi h0i hti _ Qseed' q C hq hq1 hC hQ' hE'
  obtain ⟨hr,hrr,hll⟩:=actual_compression_rows R P _ _ hP hPP hR hL'
  exact ⟨hr,hrr,hll,hB,hB',hD,hD'⟩

end XuGap.ActualStationaryRectangularCurved948
end
#print axioms XuGap.ActualStationaryRectangularCurved948.literal_grams
#print axioms XuGap.ActualStationaryRectangularCurved948.actual_same_curved_rows
