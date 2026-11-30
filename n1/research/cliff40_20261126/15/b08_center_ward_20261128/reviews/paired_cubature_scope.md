# Independent certification of the two-bond vacuum difference and Ward odds

At both endpoint masses on the eight sampled exteriors, the joint conditional vacuum integral differs strictly from the product of the two anchored single-bond integrals. Eight differences are positive and eight negative. The 112-bit Arb replay gives $3.6\times10^{-6}<|\mathrm{difference}|<4.57\times10^{-5}$ in all sixteen cases. The signed quantity uses the same old-field Pfaffian to normalize all three replacement ratios. [Interval cubature](../physical_period/certify_pair_cubature.py) · [Paired archive](../physical_period/two_temporal_bonds.xz)

**Staples and inverse errors.** I reconstructed the sixteen raw staples from the ninety-six three-link paths in their original Wilson order. All 64 binary64 staple coordinates matched bit for bit. Both the old bond and its staple also matched the recorded pair at each mass. For certification each path quaternion is divided by its own norm before multiplication, as in the physical residual stencil. The exact Wilson concentration is $z=4\log(N)\,|\mathrm{staple}|$, and the cubature rotates by the unit staple quaternion. For each stored compressed inverse column with full solution error $e_j$, every real and imaginary coordinate differs from the corresponding dyadic iterate by at most $e_j$. I checked both endpoints of all 18,432 real coordinate intervals against their exact dyadic centers and errors. [Staple generator](../physical_period/staple_paths.cpp) · [Path records](../physical_period/staple_paths.txt) · [Full residuals](../physical_period/certify.hpp)

**Weights and orientation.** With $\theta_k=k\pi/6$ for the five radial nodes, discrete sine orthogonality gives the radial weights

$$
\frac{\sin\theta_k}{3}\sum_{j=1}^5\sin(j\theta_k)\frac{jI_j(z)}{I_1(z)}.
$$

Here $I_j$ is the modified Bessel function. The character means follow by integrating $e^{z\cos\theta}\sin\theta\sin(j\theta)$ and using $I_{j-1}(z)-I_{j+1}(z)=2jI_j(z)/z$. Each of five azimuths receives vertical weights $(5,8,5)/90$. The degree-four polynomial rule is thus exact on each sphere. The Arb sum retains the signs of all cubature weights. For the two compressed blocks the determinant lemma gives the first squared Pfaffian ratio, then the second squared ratio after the full Schur update. The positive spatial floor plus mass holds for arbitrary temporal links, so a continuous path from the anchor fixes the positive root in both steps. Subtracting the unchanged second integral inside the outer weighted sum produces the signed joint-minus-product difference. [Schur formula and polynomial degree](paired_temporal_fibers.md)

I independently integrated the unsplit $24\times24$ determinant at all $75^2$ node pairs with 160-bit balls for the $N=39$ cold exterior, origin 13, $m=-1/2592$. The joint integral was positive, and the direct joint-minus-product enclosure lay in $(-5.6\times10^{-5},-4.4\times10^{-5})$. All sixteen sharper Schur enclosures exclude zero. These inequalities certify the vacuum integrals. The marked-row cubature in the [earlier review](paired_temporal_fibers.md) retains its stated binary64 precision.

**Ward odds.** Let $r\ge0$ be the effective hot-to-cold weight ratio. Mixing the two six-row enclosures with weights $1,r$ yields the unnormalized numerator $P=s_2\tau_1-s_1\tau_2$ and determinant $D=c_1\tau_2-c_2\tau_1$, both quadratic in $r$. Independent interval multiplication of the mixed rows at $N=39$, origin 13, gave at both masses

$$
10^{18}P(3)<-265000,\qquad
10^{18}P(10)>262000,\qquad
10^{18}P(50)<-4656000.
$$

Writing $D=d_0+d_1r+d_2r^2$, the exact coefficient replay gives $d_2>5\times10^{-14}$, $d_1>10^{-13}$, and $D(3)>16\cdot5\times10^{-14}$. Consequently $D(r)/(1+r)^2>5\times10^{-14}$ for $r\ge3$. The numerator has exactly two distinct simple roots, one in $(3,10)$ and one in $(10,50)$. At origin zero the numerator exceeds $9\times10^{-15}(1+r)^2$ for every $r\ge0$. At $N=36$ the numerator has one positive root in $(1,2)$ at origin zero and in $(1,3)$ at origin 12. The normalized determinant exceeds $5\times10^{-14}$ throughout the first bracket by concavity of $D-5\times10^{-14}(1+r)^2$, and is below $-5\times10^{-14}$ throughout the second by convexity of $D+5\times10^{-14}(1+r)^2$. These are roots in two-exterior mixing odds at fixed bare mass. The unrestricted exterior distribution remains undetermined. [Exact sign-polynomial replay](../physical_period/paired_fibers.py)

Reviewed SHA-256 digests are `ff1b7e206523426029eceeeb65d141b77bfd7327c29533431e76a1694c49d062` for the Arb checker, `129346f59ac672c2c1efdbca36e2b970c479c11d632123d4435dffa5e0729668` for the staple generator, `4bd49accff7417f2d9b88a0bbe9e1e7dbddaf7ce69579c2a67c44af838fbcd35` for the paths, and `d90f37ed8fc96c61852e1d00fa0bc31b07586e3a8581558017d507ee58d20282` for the sign-polynomial replay.

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 30, 2026.
