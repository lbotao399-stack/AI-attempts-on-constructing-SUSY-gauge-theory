# Exact pole fixture for the normalized 81-path kernel

## Scope
This is an obstruction to a coupling-independent complex coarse radius for the individual normalized kernel **at fixed staircase-relative fine coordinates**. It is not an obstruction to analyticity after fine integration, nor a proof that C12 or C13 is impossible. It identifies a missing cancellation or contour argument required by the uniform-radius approach.

## Construction

Use the increasing-coordinate forest and a periodic fine lattice of size (6,3,3,3), with two coarse cells along direction 0. Consider the coarse direction-0 link from the first to the second cell. At the identity coarse real center, set every forest link to the identity. Set all other links to the identity except those specified below.

For each of the 27 transverse offsets, the three longitudinal paths have products (the forest endpoint transports are identity)

\[
 A_0 A_1\bar U R,\qquad A_1\bar U R B_0,\qquad \bar U R B_0 B_1,
\]

where the A's are the internal longitudinal links in the source cell, the B's are those in the target cell, and R is the fixed relative boundary link. In the increasing-coordinate forest the direction-0 internal edges at transverse offsets other than (0,0,0) are free.

Write \(A=i\sigma_1\). At transverse offset (1,0,0), choose \(A_0=A\), \(R=1\), and the other internal links identity. At (2,0,0), choose \(B_1=A\), \(R=-1\), and the other internal links identity. Their path sums are respectively \(A\bar U+2\bar U\) and \(-2\bar U-\bar U A\).

For the remaining 25 offsets keep all internal links identity, choose eleven pairs of opposite residual links \(1,-1\), and choose the final three residual links

\[
 1,\quad \frac{-1+i(\sigma_1+\sigma_2+\sigma_3)}2,
 \quad \frac{-1-i(\sigma_1+\sigma_2+\sigma_3)}2.
\]

Each is in SU(2); their sum, including the eleven pairs, is exactly zero. Thus the full average of all 81 paths is

\[
 M(\bar U)=\frac{A\bar U-\bar U A}{81}.
\]

For \(\bar U(\theta)=\exp(i\theta\sigma_3/2)\),

\[
 M(\theta)=\frac{2i\sigma_2\sin(\theta/2)}{81},\qquad
 \det M=\frac{4\sin^2(\theta/2)}{81^2},\qquad
 \operatorname{Tr}(\bar U^{-1}M)=0.
\]

In particular the normalized kernel's numerator is identically one. With normalized SU(2) Haar measure the denominator is the entire even function

\[
 Z(z)=\sum_{n=0}^{\infty}\frac{(z^2/4)^n}{n!(n+1)!},
 \qquad z=\frac4{g^2}\sqrt{\det M}.
\]

This formula does not require choosing a branch of the square root: Z is even. The alternating series at \(4i\) gives

\[
 Z(4i)\le \sum_{n=0}^4\frac{(-4)^n}{n!(n+1)!}
 =-\frac1{45}.
\]

The subsequent terms decrease in magnitude and start with a negative term. Since \(Z(0)=1\), there exists \(0<\beta<4\) with \(Z(i\beta)=0\). Set

\[
 \theta_g=2i\operatorname{arsinh}(81\beta g^2/8).
\]

Then the denominator vanishes and the numerator is one. The zero has finite multiplicity because the composed denominator is analytic and equals one at zero. Consequently the individual kernel has a nonremovable pole and

\[
 |\theta_g|\le 81\beta g^2/4<81g^2.
\]

This is an exact configuration, not a small-field expansion. It is within the original compact fine integration domain at the real coarse center, with no restriction of the 81-path average or of the fine domain.

## Consequence and limitation

The fixed-relative-coordinate pointwise complex majorant cannot have a coupling-independent positive coarse analytic radius for arbitrary compact fine links, even at the identity coarse center. A proof that assumes such a pointwise majorant for the full compact kernel therefore fails. The radius proportional to \(g^2\) in the companion first-block note avoids this pole.

This does not establish a pole of the integrated physical output. With the **original** fine links fixed, rather than the staircase-relative ones, the denominator is independent of the coarse link and the numerator is entire in its complex coordinates. An alternative proof can exploit this by integrating before continuing, or by a locally supported contour/gluing identity that leaves all rough denominators controlled. It must preserve the exact normalized kernel and the full source coefficients. Neither uniform all-order scale bounds nor the later-depth interacting scalar stability follows from the fixture.

The executable rational quaternion check verifies all 81 paths at each of two independent controls \(\bar U=1,i\sigma_3\), the endpoint forest transports, the boundary crossing, and the strict sign of the alternating-series upper bound. The analytical path identity and the intermediate value argument above establish the pole for continuous \(\theta\); the finite checks are supporting tests, not a substitute for the proof.
