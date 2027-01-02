# Actual local determinant and Haar radial first two Taylor inputs

This source derivation concerns the exact master numbered determinant localPair and Haar classes, not its unresolved long determinant tail, and is conditional on their original local no-hole selected incidence and exact gauge-covariant physical source reentry.

## Actual local determinant formula

The master uses `actualExplicitMasterDetClassGradedMayerJan02`: the same local selected row roster, the current chart A_sigma, the true radial coarse fields Vr and literal shared Tr, and AF=`actualExplicitSameTableFlatGramJan02`. AF is a genuine flat reference, built with T.exactFlatTable432, empty seed sites, same forest, normalized exact flat mean and full selected Gram. It is not the endpoint curved V Gram.

For each link e the three principal windows from `ActualOldReversePhysicalAllWindowsCore432.actualOldReversePhysicalAllWindows432` are identical in geometry for c=0,1,2: the midpoint patch is a function of e only and contains all actual physical colors. Inactive physical columns receive the original identity completion. The exact original localPair value in `ActualFirstWindowDeterminantNumericalRole432` is
[
 F_e(s)=\frac12int_0^infty\mathrm{tr}_3[(A_{F,e}+u I)^{-1}_{ee}-(A_e(s)+u I)^{-1}_{ee}],du .
]
Here A_e is the principal window restriction of fullSelectedGram of the actual `actualCorrectedDetRadialRowsJan02`. Indeed `actualRtilde` equals the centered column of its own inverse principal submatrix, and the e diagonal is exactly the displayed block. The sum of all three colors precedes the single Mayer; a separately marked color is not the source.

At zero radial parameter, Vr is pure gauge on all complete coarse dependencies of every possible row touching the e window. Conjugate by the fixed pure-gauge rotations (not a parameter-dependent refit) to the literal flat chart. True same local incidence, including exact selected and column inactive-identity flags, makes A_e(0)=A_{F,e}. In this chart global constant color covariance of the original finite physical rows forces every block of A_e(0) to be scalar on the three-dimensional adjoint representation, hence A_e(0)=B_e tensor I_3. Without actual selected no-hole and fixed-tree incidence equality, this equality is not implied by merely knowing the Gram is positive.

## Why the first derivative really vanishes locally

On the protected analytic branch all radial link Lie-algebra arguments vary linearly in s. At the identity chart, the first differential of each spatial block A'_{ij}(0) is a linear map of these true Lie-algebra directions. Each direction transforms in the adjoint of SU(2), and exact global color rotation covariance is
D A_{ij}[Ad_g x]=Ad_g D A_{ij}[x] Ad_g^-1.
For each actual direction, taking the color trace gives an invariant linear functional on the adjoint 3. There is no nonzero such functional: averaging any vector over SO(3) gives zero, or use 180-degree rotations about coordinate axes. By linearity the sum over every physical link direction also has
[
 \mathrm{tr}_3 A'_{ij}(0)=0
]
for every pair of spatial indices. This does not say every individual color entry or the whole block is zero. It does not use cyclicity in spatial indices, and it does not require evaluating the actual perturbation outside this local window.

Let R_u=(A_e(0)+u I)^-1. Its blocks are scalar multiples of I_3 because A_e(0)=B_e tensor I_3. Hence for the exact rooted block
[
 \mathrm{tr}_3[(R_u A'_e(0)R_u)_{ee}]
 =sum_{i,j}(B_e+u I)^{-1}_{ei}(B_e+u I)^{-1}_{je}\mathrm{tr}_3 A'_{ij}(0)=0.
]
There is no movement of the root or of the local trace.

## Controlled integral and actual Taylor orders

The true selected principal Gram has a positive eigenvalue lower bound lambda at zero. Its finite analytic germ has nearby lower bound lambda/2, yielding operator inverse norm at most 1/(lambda/2+u). Write A_e(s)=A_e(0)+s A'_e(0)+O(s^2). The exact resolvent identity twice gives
[
 (A_e(s)+u I)^{-1}
 = R_u-sR_u A'_e(0)R_u+E(s,u),
 qquad
 \|E(s,u)\|\le C s^2 [(\lambda/2+u)^{-2}+(\lambda/2+u)^{-3}].
]
This follows from the O(s^2) matrix Taylor remainder and the second-order product of two differences A_e(s)-A_e(0); every inverse in the remainder has the above bound. Both scalar majorants are integrable on [0,infty), so the exact localPair integral F_e is O(s^2), and F_e(0)=0. Thus its h0/h1 in actualOldShortTaylor432 vanish by a difference quotient, even without interchanging an unevaluated derivative through the improper integral. This is local stationary Gram positivity, not a physical mass-gap assumption.

Haar is simpler: master `actualExplicitMasterHaarClassGradedMayerJan02` uses `actualCorrectedHaarRadialEnergyJan02 rad s` of the fixed actual endpoint aAN norm, namely -log of the actual squared sinc(s*rad). It is analytic even near s=0 with value zero (and in the actual normalized SU2 convention any constant scale in the sinc argument does not change the first two zero conditions). In particular it is O(s²), as needed by the same unscaled endpoint theorem. No varying mean or new z is inserted.

The original current source then uses grade2 = -outer T2 and grade3 = -outer R2, grade1=0; one Mayer at zeta=1. This establishes exactly the h0/h1 local proof route under the enumerated same-source reentries. The original full current local price, uniform D2 and higher order bound, and long-tail measured weighted fit are independent remaining obligations. Native formalization of the actual root/window gauge covariance and fixed selected reentry must be supplied, rather than replacing the missing proof with an arbitrary color-invariance premise.
