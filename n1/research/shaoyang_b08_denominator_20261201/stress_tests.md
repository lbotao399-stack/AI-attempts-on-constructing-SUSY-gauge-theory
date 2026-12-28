# Independent pressure tests of the proposed inference routes

“Independent” here refers to different mathematical tests, not independent authorship. All fixtures are auxiliary exact algebra, never an asserted Wilson gauge background or a replacement for the physical source.

## A. Correlation destroys the uncorrected implication

Let an exterior h be uniformly ±1. Let `A1=h,A2=1,B1=0,B2=h+epsilon`. Interiors can be arbitrary conditionally independent variables unused by these conditional averages. Shared-exterior determinant `E(A1 B2-A2 B1)=1`; original product-of-means determinant is zero. The correction is exactly `Cov(A1,B2)-Cov(A2,B1)=1`. Both standard deviations in that covariance are one, so (C3) is saturated. Changing B1 to 1 makes the shared determinant zero while the product-of-means determinant is -1. Thus either a false margin or a hidden margin can result. The verifier also checks (C1) on a separately chosen nonproduct 3-by-3 coupling, without using this diagonal fixture.

## B. Strict E/B Gram and full-current floor do not rule out inverse tails

In real R4 take

    J=diag(1,1,-1,-1), x=(3/5,0,4/5,0), z=(0,1,0,0),
    E=x/2+z, B=x/2-z, a=<x,Jx>=-7/25,
    r=Jx-a x, y=x+epsilon r.

The complete current is x=E+B. Its norm is exactly one; no interference is omitted. The full E/B Gram is `[[5/4,-3/4],[-3/4,5/4]]` with eigenvalues 1/2 and 2, determinant one. The response has norm squared `1+epsilon^2*576/625>=1`. Nevertheless the Ward-shaped determinant in (M3) is exactly `-576 epsilon/625`. It vanishes at zero and can be arbitrarily small while all the listed floors stay fixed.

With epsilon uniformly distributed in [-1,1], `Prob(|d|<=u)=min(1,625u/576)`. Inverse q-moments diverge for q>=1, and equal `(625/576)^q/(1-q)` for 0<q<1. Replacing epsilon by `m^k` realizes the threshold 1/k. This is a continuous analytic fixture, not merely a finite simulation. It refutes the proposed implication from those Gram hypotheses, not physical conditioning with further source identities. There are no omitted configurations in this fixture; even zero truncation error leaves the zero determinant.

## C. The #223 rate boundary is sharp at its stated information level

Let `epsilon_N=exp[-(5/2)N log N]`, `d_R=epsilon_N`, `d=0`. The stated error rate holds with equality; no denominator margin follows. At `d_R=3 epsilon_N,d=2 epsilon_N`, the triangle lower bound is attained. These auxiliary scalar sequences show why a strictly slower decaying retained lower bound, or an explicit constant comparison at the boundary, is necessary.

## Failed route and replacement

Attempt: use strict complete-current shape, positive E/B Gram and the sparse-center error to infer an actual determinant lower margin. Failure: (M3) is a cross pairing with the response y; its component along r can vanish. Attempt: improve that pairing by sharing exterior fields. Failure: test A shows the covariance correction can consume the entire claimed margin. Replacement: compute the actual corrected retained determinant at the same mass and demand (M2), or certify the actual polynomial data in (M4). Neither supplier has been evaluated here. No endpoint sign is attempted.
