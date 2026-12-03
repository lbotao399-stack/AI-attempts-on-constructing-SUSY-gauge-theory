# Zero bare mass as a physical sea reference

Wilson–Majorana B08/C14, [Issue 107][issue], input [61ae3e00][input]. Take $V=N^4$, $3\mid N$, $N\ge36$, finite Wilson stiffness $\beta>0$, periodic spatial links and the antiperiodic temporal spin seam. Write $p_m=\operatorname{Pf}(CD_m)/\operatorname{Pf}(C)$ for the oriented Pfaffian. The [November Wilson stencil and vacuum comparison](november_qcd_source_review.md) identifies the donor matrix on adjoint links with matched spin boundaries. Here $\mu$ denotes pure Wilson probability and $\nu_m$ has density $|p_m|/L(m)$ relative to $\mu$, where $L(m)=\int |p_m|d\mu$. At each fixed cutoff,
$$
 \int p_0^{-q}\,d\mu<\infty\quad(0<q<9V/8),\qquad
 \int p_0^{-q}\,d\mu=\infty\quad(q\ge3V/2).                               \tag{1}
$$
Thus direct reweighting from zero to any finite mass with positive normalization has finite second moment. The reverse comparison from $-1/2\le m<0$ to zero [diverges](absolute_sea_mass_crossing.md). The [earlier angular estimate](angular_physical_inverse_moments.md) gives cutoff-uniform clipped-ratio bounds at moment order of size $\beta^2$. Equation (1) treats the unscaled inverse, with cutoff-dependent constants. The exact threshold appears in (6) below.

**Small eigenvalues of the Wilson term.** Write $\lambda_1\le\lambda_2\le\lambda_3$ for the lowest eigenvalues, with multiplicity, of one real adjoint color copy of the covariant half-Laplacian $W=\operatorname{Re}D_0$. Its quadratic form is one half of the sum of squared signed link differences, where the only negative boundary sign is the temporal seam. For sufficiently small $u>0$ there are constants $c_N,C_N>0$ such that under product Haar
$$
 c_N u^{3V}\le \Pr(\lambda_1\le u)\le C_N u^{3V}.
$$
Use a seam-free spanning tree. Tree gauge leaves $K=3V+1$ independent Haar rotations on the other bonds. A normalized real mode of energy $\lambda$ has total squared bond discrepancy $2\lambda$. The tree path bound gives displacement from the root value at most $\sqrt{2(V-1)\lambda}$ at each site in that gauge. Its maximum modulus is at least $V^{-1/2}$, hence its root modulus is at least $V^{-1/2}/2$ when $\lambda$ is small enough. Its normalized root direction must be carried to within $C_N\sqrt\lambda$ of its prescribed sign on every remaining bond. Cover the root sphere by $C_N/u$ caps of chord radius $\sqrt u$. For any fixed direction a Haar rotation hits a specified chord cap of radius $\delta\le2$ with probability $\delta^2/4$. The upper bound follows. Conversely choose the axis of one ordinary spatial non-tree bond as root direction, in a measurable orientation. Require each of the other $3V$ rotations to hit its prescribed signed direction within $\sqrt{2u/3}$. The constant trial direction in tree gauge has energy at most $u$ after normalization. This event has probability $(u/6)^{3V}$. Wilson probability is bounded above and below by positive multiples of Haar at fixed $N,\beta$.

For $0<u\le v$ both small, take orthonormal real modes of energies at most $u,v$ on the same tree. The two root vectors scaled by $\sqrt V$ have Gram matrix within $C_N\sqrt v$ of the identity, since the transported modes are within $C_N\sqrt v$ of their root values and are orthonormal in the volume sum. Normalize the first and orthogonalize the second. The resulting orthonormal frame has chord errors at most $C_N\sqrt u,C_N\sqrt v$ on each bond, respectively. Net the first direction to $\sqrt u$, rotate the second into the resulting perpendicular circle by an angle of order $\sqrt u$, then net that circle to $\sqrt v$. At most $C_N/(u\sqrt v)$ frames suffice. For a fixed frame, conditional on the first image, the second image is uniform on its perpendicular great circle. A sphere cap of chord radius $C_N\sqrt v$ intersects any such circle in a fraction at most $C_N'\sqrt v$. Thus
$$
 \Pr(\lambda_1\le u,\lambda_2\le v)\le C_N u^{3V}v^{3V/2}.                \tag{2}
$$

At a zero of $W$, parallel transport fixes the whole real field from its root. A proper temporal rotation on a closed time loop has a $-1$ eigenspace of dimension at most two. The antiperiodic seam therefore gives $\dim\ker W\le2$. By compactness $\lambda_3$ has a strictly positive minimum at each fixed $N$. The increasing singular values of $D_0$ dominate the respective eigenvalues of the four-spin copy of $W$, by accretivity and the min–max principle. Counting one singular value per skew pair gives $p_0\ge c_N\lambda_1^2\lambda_2^2$, using positivity by mass continuation. Split (2) into dyadic ranges $u=2^{-j},v=2^{-k}$ with $j\ge k$, assigning the intervals their upper endpoints. The geometric sums for the inverse moment converge when $2q<3V$ and $4q<9V/2$. Where $\lambda_2$ is bounded away from zero the one-direction estimate suffices.

**Upper Pfaffian estimate.** Let $P$ project onto a real normalized lowest eigenfield of $W$ tensored with the four spins, and put $Q=I-P$. The covariant central differences are real skew operators on color-site space, so $PD_mP=(\lambda_1+m)P$. The Wilson term has no off-diagonal block. The sum of the norms of the four central differences acting on that eigenfield is at most $\sqrt{8\lambda_1}$ by Cauchy–Schwarz and the bond energy. This bounds both off-diagonal Dirac block norms. With $s=\lambda_1+|m|>0$, conjugate $D_m$ on both sides by $P/\sqrt{s}+Q$. The resulting norm is at most $1+2\sqrt8+9<20$ for $|m|\le1$. Restoring the determinant on the four-dimensional space $P$ yields
$$
 |p_m|\le20^{6V}(\lambda_1+|m|)^2 .                                       \tag{3}
$$
At $s=0$ use continuity. The one-direction probability lower bound and integration of the inverse power give the divergent range in (1), including its logarithmic endpoint.

**The change at zero mass.** If $p_h<0$ at $h<0$ and $p_0>0$, some mass between $h$ and zero has a Dirac zero. Its real part implies $\lambda_1\le|h|$. Equations (2)–(3), using just the one-direction upper probability bound, give
$$
 0\le L(h)-\int p_h\,d\mu=2\int_{p_h<0}|p_h|\,d\mu
 \le C_{N,\beta}|h|^{3V+2}.                                                \tag{4}
$$
The signed integral is a polynomial. Its mass expansion and that of the absolute integral therefore agree through order $3V+1$ in the sense of Taylor remainders at zero.

Let $\mathcal A$ denote the [affinity of the normalized absolute sea laws](absolute_sea_mass_response.md). At each fixed admitted cutoff the two directional limits are
$$
 \lim_{h\to0}\frac{1-\mathcal A(0,h)}{h^2}
 =\frac18\operatorname{Var}_{\nu_0}\!\left(\frac{\partial_m p_0}{p_0}\right)>0,
 \qquad
 \lim_{h\to0}\frac{\chi^2(\nu_h\Vert\nu_0)}{h^2}
 =\operatorname{Var}_{\nu_0}\!\left(\frac{\partial_m p_0}{p_0}\right).      \tag{5}
$$
Here $\partial_m p_0$ is the polynomial derivative at zero. On the complement of the Haar-null zero set the ordinary derivatives exist. For the unnormalized square roots, the difference quotient is bounded by $\sup_{|m|\le1}|\partial_m p_m|/\sqrt{p_0}$, square integrable by (1) and compactness. Differentiating the normalization gives the centered logarithmic derivative multiplied by $\sqrt{p_0/L(0)}/2$. The squared norm of the square-root difference equals $2(1-\mathcal A)$. For the ordinary density ratio, domination of the difference quotient by $C_{N,\beta}(1+1/p_0)$ in $L^2(\nu_0)$ gives the second limit. The [homogeneous two-charge fields](heavy_ward_zero_isolation.md) at $d=1-\cos\theta>0$ have $W\ge dI$ and four reducing Dirac modes of eigenvalue $d$ at mass zero. The half real trace of $D_0^{-1}$ is therefore at least $2/d$, since the inverse on the complement is accretive. This trace is finite at the ordinary flat thermal field. Both comparisons persist on open sets of positive $\nu_0$ measure, proving strict variance. The bare mass in (5) has yet to be identified with a physical critical mass.

**Sharp inverse moment and actual likelihood.** At every fixed admitted cutoff,
$$
 \int p_0^{-q}\,d\mu<\infty
 \quad\Longleftrightarrow\quad q<\frac{9V+5}{8},\qquad q>0.               \tag{6}
$$
For each target $m'\ge-1/2$ distinct from zero the likelihood $d\nu_{m'}/d\nu_0$ has a finite moment of order $s>0$ precisely when $s<1+(9V+5)/8$. The constants below may depend on the finite lattice and its stiffness.

Work in the same seam-free tree gauge with $K=3V+1$ chord rotations. Two parallel independent color fields force every positive chord to be the identity and every negative chord to be the half-turn about the normal to their common plane. Conversely these fields have eight Dirac zero modes, the four constant spins on each of the two constant colors. The normal line labels a smooth two-dimensional set in the $3K$-dimensional chord space. The third color has the antiperiodic temporal seam. On the orthogonal complement of the eight zero modes the reference Dirac operator is invertible: the two plane colors see the periodic free Wilson stencil and only the zero momentum is singular. The normal color sees the ordinary free thermal stencil.

On dyadic shells $t/2<\sqrt{\lambda_1}\le t$, $r/2<\sqrt{\lambda_2}\le r$ with $t\le r$ small, (2)'s tree argument gives one ordered orthonormal frame with chord errors bounded by $C_Nt,C_Nr$ on its first two vectors. The Haar **volume of such frames**, with enlarged constants, is at least $c_Nt^2$. Rotate the frame in its plane through an angle bounded by $c\,t/r$. Tilt the first vector toward the normal by at most $ct$, keeping the second fixed. Then tilt the second by at most $cr$, keeping the first fixed. The three rotation axes at the origin are orthogonal, so their local Haar Jacobian is bounded below on this small Euler-angle box. Its volume is bounded below by a constant times $(t/r)tr$. The errors obey the claimed bounds at every step.

At a fixed frame write a good chord as its parallel reference times the exponential of a real infinitesimal rotation with coordinates along the two frame vectors and their normal. The three coordinate moduli are bounded by $C_N r,C_N t,C_N t$, respectively: Rodrigues' formula bounds the perpendicular infinitesimal rotation by a constant times the displacement of the specified vector. Closeness on two orthogonal vectors also bounds the displacement of their cross product. All chord charts therefore lie near the parallel reference. Haar density in these coordinates is bounded above and below. Before integrating over frames, their total volume is at most $C_N(t^2r)^K$.

Let $P$ now project onto the eight constant spin-plane sections in tree gauge, and put $Q=I-P$. In this chord box $QD_0Q$ stays uniformly invertible at fixed $N$ by continuity from the parallel reference. Both cross blocks have norm at most $C_Nr$. On $P$, the Wilson term costs at most $C_Nr^2$ by its squared-difference form. In each of the four lattice directions the projected central difference is a real skew operator on the two colors, hence a scalar $a_\mu$ times the unit skew matrix of their plane. The central difference here is the signed forward shift minus its transpose, divided by two. The Schur complement on $P$ consequently differs by at most $C_Nr^2$ from that skew matrix tensored with the spin matrix $\sum_{\mu\;{\rm axes}}\gamma_\mu a_\mu$. The Clifford relations give every singular value of this leading matrix equal to $|a|$, the Euclidean norm of the four directional coefficients. Thus $p_0\ge c_N |a|^4$ for $|a|>C_N'r^2$. On the whole eigenvalue shell, the earlier accretive lower bound gives $p_0\ge c_N(tr)^4$.

For each direction choose a non-tree chord in that direction. Such a chord exists since a tree contains no full periodic cycle. The derivative of $a_\mu$ in the chosen chord's normal rotation coordinate at the parallel reference is $1/V$ up to orientation. Indeed each constant color section has site amplitude $V^{-1/2}$, and on the plane the signed chord and its transpose have derivatives of opposite sign. No chord in another direction enters $a_\mu$. All four derivatives stay bounded away from zero on the small chord boxes. Fubini in the four chosen coordinates restricts the chord volume for $|a|\le w$ by the additional factor $\min(1,C_N(w/t)^4)$.

To integrate $p_0^{-q}$ on a shell, first insert the indicator of its good frames and integrate over normalized frame Haar, dividing the upper bound by $c_Nt^2$. Keep the eigenvalue-shell indicator until the lower bound on $p_0$ has been applied. The remaining upper estimates can then use the entire fixed-frame chord box. For $q>1$ the bounds on the resulting shell integrals are as follows, up to constants depending on $N,q$:
$$
\begin{array}{c|c|c}
\text{shell} & \text{region} & \text{upper bound}\\ \hline
t\le r^2 & \text{all} & t^{2K-2-4q}r^{K-4q}\\
r^2<t\le r & |a|\le C_N'r^2 & t^{2K-6-4q}r^{K+8-4q}\\
r^2<t\le r & |a|> C_N'r^2 & t^{2K-6}r^{K+8-8q}
\end{array}
$$
The last row sums the $|a|$-dyadic shells above $C_N'r^2$ using $p_0^{-q}\le C_N|a|^{-4q}$ and the four-coordinate volume bound. Near $q=(3K+2)/8$ each exponent of $t$ is positive. Summing over dyadic $t$ gives powers $r^{5K-4-12q}$ in the first case and $r^{3K+2-8q}$ in the other cases. The first exponent is positive even at the threshold since $K>14$. The other exponents are positive below it. Where $\lambda_2$ has a fixed lower floor the single-axis estimate applies, since $q<(K-1)/2$ here. This proves finiteness up to (6), including smaller $q$ by Hölder.

For divergence, fix one temporal seam chord near a half-turn. Use its smooth axis line on a fixed local patch to define the normal and a smooth frame on its perpendicular plane. This chord supplies the two axis coordinates and one angle. All other chords use their rotation coordinates relative to the resulting parallel reference. These are nonsingular local coordinates for product Haar. Allow all $3K-2$ transverse coordinates to vary by order $t$. Reserve one other chord per direction; the seam-free tree leaves $N^3$ temporal seam chords. For fixed other coordinates in a sufficiently small $c_Nt$ box, adjust the normal coordinate of each reserved chord within order $t$ to enforce $|a_\mu|\le t^2$. The four scalar derivatives just computed and their direction independence give four intervals of length at least $c_N t^2$. The fixed-frame center values are $O_N(c_Nt)$, so the adjusted intervals fit by decreasing the box constant for the other coordinates. The resulting set has measure at least $c_Nt^{3K+2}$. Its eight-dimensional Schur norm is at most $C_Nt^2$, hence $p_0\le C_Nt^8$. Layer-cake integration gives divergence at $q=(3K+2)/8$ and above. The Wilson density has a positive minimum at fixed cutoff.

Finally at the reference of this tube the target operator with $m'\ge-1/2$, $m'\ne0$, is invertible. In each free color sector a zero would require every momentum sine to vanish and $m'$ to cancel a sum of terms $1-\cos p_\mu$, each then zero or two. The nonzero masses in this range exclude that equality. On a smaller compact tube patch $|p_{m'}|$ is bounded below, so the divergence part applies to $\int |p_{m'}|^s p_0^{1-s}d\mu$. Compactness and (6) give finiteness below the threshold. This proves the moment classification for the normalized absolute likelihood.

Internal OpenAI Codex researcher `transfer_review` derived the sharp threshold. Reviewer `scope_review` independently checked the frame volume, the four independent Schur coordinates, the shell powers and the divergence at equality. [Exact Schur-coordinate and shell checks](check_zero_sea_inverse_threshold.py).

[Exact cutoff and spin checks](check_zero_sea_mass_boundary.py). Li Botao, human operator. OpenAI Codex calculation. Internal OpenAI Codex researchers `scope_review` and `transfer_review` independently checked the one- and two-color estimates. They contributed the strict variance and the four-spin compression estimate, respectively.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/61ae3e005b902f56a500f1e7ded044610a01d4cf
