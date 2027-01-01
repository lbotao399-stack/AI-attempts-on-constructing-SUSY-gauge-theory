# The finite mass coefficient on the doubled lattice

## Shared parameters

Let $N$ be the fermion period, $V=|\Lambda_N|=N^4$, $d=6V$, and $C$ the on-spin charge form. The gauge integral runs over $\Lambda_{2N}$, followed by `Paper.fermionLinks` and the seam `Paper.opposite N`. Write $D$ for the resulting overlap. The common functional $\langle A\rangle$ divides the gauge integral of the Berezin coefficient of the Gaussian times $A$ by the gauge integral with $A=1$. [Mass](TargetCenteredSusceptibility/Mass.lean) uses exactly this ordering and the vacuum `vacuumZ`, whose nonvanishing follows from the native Step 3 theorem.

Define $P(m)$ by replacing $D$ by $D_m=mI+(1-m)D$ in the numerator. Keep $C$, the Wilson weight, the seam and the denominator fixed. Set $Q=[m^2]P(m)$. For $A=C D$ and $H=C(1-D)$ the degree-$j$ coefficient before division is the integral of
\[
 w(U)\,\mathrm{Ber}\left(G(A)\,\mathrm{quad}(H)^j\right)/j!.
\]
The affine Gaussian expansion in [Gaussian](TargetCenteredSusceptibility/Gaussian.lean) is finite. [Tame](TargetCenteredSusceptibility/Tame.lean) restricts the field operator to the regular set, uses continuity there and applies the Step 3 integrability theorem at each order. The Wilson weight discards the complement. This proves the full complex polynomial identity with ordinary integration. In particular $Q$ is half the second derivative.

## One radius and a fixed orientation

For all large $B$ the original index theorem gives $\epsilon(B)>0$ for all $N=M\,2B$. Fix $0<r\le\min(\epsilon(B),10^{-3})$ first. On $SU(2)$ one has
$\|g-1\|^4=(2-\operatorname{Re}\operatorname{tr}g)^2$.
Apply the smooth transition from zero to one to $2(1-\|g-1\|^4/r^4)$. This gives [a smooth trace profile](TargetCenteredSusceptibility/Plateau.lean) equal to one up to radius $r/2$ and zero from $r$ onwards. For nonzero Wilson weight each increasing plaquette lies in the required ball. The reverse plaquette has the same distance. [Guard](TargetCenteredSusceptibility/Guard.lean) now gives regularity and index in $4\mathbb Z$ at the exact seam, and uses the native bilinear vanishing theorem at each site. This works for every real $\beta$. A previously selected cutoff and sequence would still need the corresponding support argument.

On each such field let $P_s$ be the Wilson sign projection, $P_5$ the positive grading projection and $R$ the real form. For $T=P_s,P_5$, put $W(T)=1+(i-1)T$. Since $T^\top R=RT$,
\[
 W(T)^\top(-R)W(T)=R(2T-1),\qquad
 \det W(T)=\exp(i\pi\,\operatorname{tr}(T)/2).
\]
The traces differ by a multiple of four. Thus the two congruences have **equal** determinant factors. [Index](TargetCenteredSusceptibility/Index.lean) obtains the oriented Pfaffian value one in the mass units at $m=-1$ as well as at $m=1$. For real $m$, $D_{-m}=(2D-1)D_m^*$ and the sign factor has determinant one. The squares of the centered Berezin polynomials for $-m$ and $m$ agree. Polynomial factorization over $\mathbb C$ leaves two possible signs. Evaluation at one fixes the plus sign since the mass coefficient there is nonzero. This [argument](TargetCenteredSusceptibility/Flip.lean) includes configurations with zero modes at $m=0$. Integration therefore removes all odd orders.

## The local subtraction

Write $A_0$ for `bareAddMark`. Homogeneity of the Pfaffian of size $2d$ gives the normalized additive polynomial
\[
 F(t)=(1+t)^d P(t/(1+t)).
\]
[Homogeneous](TargetCenteredSusceptibility/Homogeneous.lean) and [Moments](TargetCenteredSusceptibility/Moments.lean) prove the finite coefficient calculation before integration. The first two moments are
$\langle A_0\rangle=d$ and $\langle A_0^2/2\rangle=\binom d2+Q$.
By [Bilinears](TargetCenteredSusceptibility/Bilinears.lean) the shifted insertion $B$ is both $A_0-d$ and half the sum of the two lattice bilinears over the whole torus. Expanding its square yields
\[
 \langle B^2/2\rangle=\binom d2+Q-d^2+d^2/2=Q-3V .
\]
The $3V$ term must therefore be **added** when recovering $Q$. The fields at coincident sites still occur in the remaining square.

## Fitted and singular matrices

For the bilinear block $z$ of any `Blocks Z` write $W_{uv}$ for the ordered zero-mode readings at spacing $a$. From the original definition of `latticeCorrelation` the two site sums contribute $a^8$. If the row $r$ satisfies $\sum_u r_u z_{uv}=1$ for each $v$, [Reading](TargetCenteredSusceptibility/Reading.lean) gives
\[
 a^8(Q-3V)=\tfrac18\sum_{u,v}r_u r_v W_{uv}.
\]
The product is bilinear, without conjugation or a product of integrals. For an arbitrary block one can instead use the row $(1,1)\operatorname{adj}(z)$ and multiply the left side by $(\det z)^2$. This [undivided identity](TargetCenteredSusceptibility/Array.lean) holds for singular $z$ too. It can degenerate to zero. With a recovering row, $a>0$ and $|W_{uv}|\le T$, the bound is
\[
 |Q|\le 3V+\frac{\|r\|_1^2 T}{8a^8}.
\]
In `all_grids` the block is that of the actual `A.Z i j` and $a=p_i/N_{ij}$. The sequence, a recovering row when needed and its conditioning, and the size of the four full readings have no uniform estimate in this result.
