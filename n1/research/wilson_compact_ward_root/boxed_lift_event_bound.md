# A spatial box lift controls every source degree and every plaquette orientation

Li Botao with OpenAI Codex. Wilson–Majorana B08/C14. On the original thermal torus let $m=-a$ with $a=A/\beta$, $A>0$ fixed, $\beta=4\log N$, $V=N^4$, and $N$ sufficiently large. The [earlier spatial lift][prior] bounds the unconditional absolute vacuum in the physical signed units by $\exp[C(Na+Va^{5/2})]$. Its projection acts on the whole spatial slice, and its bound for general orthonormal source rows costs $(C/a^3)^j$ at degree $2j$. We obtain a comparison at $t=a/\sqrt2$ simultaneously over all degrees and on specified events for any chosen plaquette orientation.

Fix an axis of that orientation for time in the comparison only. At each slice perpendicular to it take the three-dimensional version of the [Neumann boxes][boxes] of side between $L=\lfloor a^{-1/2}\rfloor$ and $2L$. Use the same boxes and the same threshold $2a$ on every slice, with cuts excluding every coordinate seam from every box interior. Denote by $P$ the projection below $2a$ in the spatial boxes, tensored with spin identity. Its color rank per slice is at most $C N^3 a^{3/2}$ by the three-factor Neumann heat trace. It depends only on within-slice links and is independent of which coordinate seam carries the fermionic minus sign. With $D$ the original Wilson operator, let $M=D+2aP$ and $p_{\rm lift}$ be its oriented positive normalized Pfaffian. Dropping the bonds not internal to the spatial boxes gives $\operatorname{Re}D\ge aI-2aP$, so $\operatorname{Re}M\ge aI$ in either spin structure. Accretive continuation and $\gamma_5$-Hermiticity give $p_{\rm lift}=|\det M|^{1/2}$.

## Omitting singular directions at the physical mass scale

The independent internal Codex reviewer supplied the following direct determinant bound. Put $U=I-2aM^{-1}$. This is a contraction since $\|(M-2aI)v\|^2\le\|Mv\|^2$. One has

$$
 M^{-1}D=I-P+UP.                                                     \tag{1}
$$

In dimension $d=12V$, omit the $k$ smallest individual singular directions. Let $Q$ project onto their right singular subspace. Replace those columns of $D$ by $t$ times an isometry onto the corresponding left singular subspace. The absolute determinant of the resulting matrix is exactly $t^k$ times the product of the largest $d-k$ singular values of $D$, including at kernels.

On the orthogonal complement of $Q$ diagonalize $S=(I-Q)P(I-Q)$ restricted to that space. At most $k$ eigenvalues lie strictly between zero and one, since $S(I-S)=(I-Q)PQP(I-Q)$ has rank at most $k$. For a unit eigenvector of eigenvalue $u$, its components in $P$ and $I-P$ have lengths $\sqrt u$ and $\sqrt{1-u}$. In the left-relative matrix formed by multiplying by $M^{-1}$, (1) bounds this column length by $\sqrt u+\sqrt{1-u}$. It is at most one at the endpoints and at most $\sqrt2$ for each of the at most $k$ mixed vectors. The $k$ replacement columns have relative norms at most $t/a$. Hadamard's inequality therefore bounds the relative determinant by $(\sqrt2\,t/a)^k$. For $t=a/\sqrt2$ it is at most one. Taking $k=2j$ and square roots gives the original undivided cofactor norm $F_j$ (product of the largest $6V-j$ paired magnitudes) and

$$
 t^j F_j\le p_{\rm lift},\qquad H_t=\max_{0\le j\le6V}t^jF_j\le p_{\rm lift},
 \qquad t=a/\sqrt2 .                                                 \tag{2}
$$

The rows may depend on the gauge field. By monotonicity this covers the earlier clip $a e^{-1/2}$. The [optimal matrix theorem][sharp] increases the threshold throughout (2)–(3) to $2a/(1+\sqrt2)$. For instance in units $a=1$, take $M$ with diagonal $(1,1)$ and off-diagonals $b,-b$, with $P=\operatorname{diag}(1,0)$. At $b=\sqrt2-1$, $D=M-2P$ has singular values $1+b,1-b$ whereas $|\det M|=1+b^2$. Already for ordinary determinant clipping this rules out threshold one under the stated accretivity hypothesis.

## Returning the auxiliary partition to the physical one

In the spin structure antiperiodic only on the comparison time axis the lift is a spatial mass matrix. In the [canonical coherent density][prior] the mass-independent pairing shear stays fixed; its middle factor changes from $\det B\,\Gamma(B^{-1})$ to the same expression at $B'=B+2aP$, here on two canonical spin copies. The original spatial occupation matrix obeys $B\ge(1-a)I$. Even when $B$ and $P$ fail to commute, $B'^{-1}\le B^{-1}$ implies $\Gamma(B'^{-1})\le\Gamma(B^{-1})$: tensor order follows by telescoping positive tensor products and then restricting to each exterior degree. The determinant ratio is bounded by $(1+2a/(1-a))^{2r}$ for spatial color rank $r$, by the positive rank perturbation $2a B^{-1/2}P B^{-1/2}$. Applying the common Fock and transfer congruences yields operator order with cost at most $\exp(C N^3a^{5/2})$ per step. Min–max for the two positive transfers followed by the thermal trace gives a partition cost $\exp(CVa^{5/2})$. Rotating coordinates gives precisely the original unlifted $Z_m$ for the rotated unconditioned denominator.

At fixed links compare the two spin seams in the **lifted** vacuum. Each lifted hop either is an original nearest-neighbor hop or stays inside one spatial box. A monomial in $(M^\dagger M)^j$ moves by at most $4jL$ in each lifted coordinate. Since no box term crosses a seam, the signs in a closed walk agree between spin choices if $4jL<N$. The singular values lie between $a$ and $9$. In the degree-$n$ Chebyshev truncation of $\log x$ on $[a^2,81]$, the uniform error is at most $2r^{n+1}/[(n+1)(1-r)]$ with $r=(9-a)/(9+a)$, by the scalar logarithm series. Use $n=\lfloor(N-1)/(4L)\rfloor$. The quarter-traces of the two logarithms therefore differ by at most

$$
 R_N=\frac{12V r^{n+1}}{(n+1)(1-r)} .
$$

It tends to zero on the running family. This comparison keeps the boxes fixed as the seam changes and precedes rotation of the gauge integral.

In the rotated auxiliary measure the pointwise density is positive. For any $k$ specified faces of the chosen orientation, reduce their coupling to $\lambda\beta$, $0<\lambda<1$. Its relative kinetic convolutions have norms at most $\lambda^{-3/2}$ per face by the [electric tilt, equations (3)–(4)][tilt]. The spatial lifted density remains a common positive multiplication on all time slices, so the same transfer Hölder bound applies also for time-dependent sets of faces. To pass from the positive lifted measure of the event to this tilted integral, each specified deficit on that event is at least $1-c$.

Consequently for $B_k$, the event with at least $k$ faces of the chosen orientation of half-trace at most $c$, and $-1<c<1$, one has

$$
 \frac{1}{Z_m}\int_{B_k} H_{a/\sqrt2}\,e^{-\beta E}dU
 \le \exp[C V a^{5/2}+R_N]\binom Vk
    [\lambda^{-3/2}e^{-(1-\lambda)(1-c)\beta}]^k .                      \tag{3}
$$

For the whole configuration space use $k=0$. Equations (2)–(3) apply to the supremum over all weighted source degrees and all orthonormal row frames before integration. For each fixed source degree a polynomial row or translation cost is harmless at the speeds below.

If $k=o(V)$ and $k/(V\beta^{-7/2})\to\infty$, the logarithm of the left side of (3) divided by $\beta k$ tends to $-(1-c)$. The upper bound follows by first taking the limit at fixed $\lambda$, then $\lambda\downarrow0$. For the lower bound the [sheet deformation][rate] only needs $k/N^2\to\infty$ and $k=o(V)$, and it applies to the original absolute Pfaffian, bounded by $H_{a/\sqrt2}$. The same exact rate holds for that absolute vacuum. In the [signed spatial cutoff and ghost estimates][ghost] only the repeated-event absolute vacuum upper bound was needed. Their entire argument therefore applies with the enlarged range $s=o(N^3)$, $s/(N^3\beta^{-7/2})\to\infty$. A signed lower bound for the retained Ward correlation is still required.

## The assessed endpoint at period 36

At $N=36$, $a=1/2592$, use the [full spatial projection][prior] in the original time direction. For temporal faces there is no seam change. The count of color eigenvalues below $2a$ is at most the covariant heat trace at time 324 times $e^{648a}$. The periodic scalar one-axis trace is less than $21/20$. Indeed on $0\le j\le9$, $1-\cos(2\pi j/36)\ge16j^2/36^2$ by the straight lower chord of sine on $[0,\pi/4]$. On the seventeen momenta with centered absolute index greater than nine the eigenvalue is at least one. Thus the trace is bounded by $1+2/(e^4-1)+17e^{-324}<21/20$. The exponential series gives $e^4>50$ and $e^{1/4}<4/3$. The color rank is less than $3(4/3)(21/20)^3<5$, hence at most four.

On the same field use the original four-dimensional $W$ and the full-volume projector below $2a$ for equation (2) of [the Schur calculation][boxes]. The periodic scalar heat trace now has four factors; it dominates also the physical antiperiodic trace term by term. The color rank is strictly less than $3(4/3)(21/20)^4<5$. Thus on **every field** at this endpoint the positive fast Pfaffian leaves at most sixteen spin-color rows carrying the sign, among $12\cdot36^4=20{,}155{,}392$ rows in total. With sources, the same sixteen rows remain after including all fast pairings. The projection for this finite rank count can extend throughout the torus.

The actual finite signed denominator consequently satisfies

$$
 1\le Z_{\rm abs}/Z_m\le Z_{\rm clip}(a/\sqrt2)/Z_m
 \le (2593/2591)^{288}<5/4 .
$$

The exponent is $2\cdot36\cdot4$. Under the absolute probability the chance that the actual oriented Pfaffian is negative is $(1-Z_m/Z_{\rm abs})/2<1/10$. This finite inequality holds without an asymptotic onset constant. For the original two-history Ward determinant of [the period-36 calculation][finite], deleting histories containing at least 2,560 nonpositive temporal faces changes it by less than $2^{-2500}$, in the original signed-vacuum units. Indeed the single marked cofactor costs at most $\sqrt2/a$ times $p_{\rm lift}$ by (2), and the mass comparison on both histories costs at most $(5/4)^2$. With $k=2560$, the temporal tilt at $\lambda=1/8$ and the spin and spatial sums in the finite calculation give the exact upper bound

$$
 4(2304N^3)^2\,2(2592)^2(5/4)^2\,[9V/(12000k)]^k < 2^{-2500}.
$$

This improves the previously established 5,184-face threshold at the same mass and precision. The sign of the integrated current on the remaining histories is still needed.

## The four-dimensional positive lift

Let $P_4$ be the block-supported four-dimensional projection of [the fast Pfaffian proof][boxes] and $p_4$ the normalized Pfaffian of $M_4=D+2aP_4$. Its rank update has rank at most $C V a^2$. For both real spin structures $M_4$ has gap $a$ and strictly positive Hermitian part. Along $M_4+uP$, $0\le u\le 2a$, the derivative of the real log determinant is nonnegative because the inverse has nonnegative Hermitian part. Thus $p_4\le|\det(D+2aP+2aP_4)|^{1/2}$. Starting at $M$ instead, the determinant lemma and $\|M^{-1}\|\le1/a$ bound the right side by $3^{\operatorname{rank}(P_4)/2}p_{\rm lift}$. In particular the four-dimensional positive lift has an actual signed-normalized log cost of at most $C V a^2+R_N$, also on arbitrary specified-face tilts as above. The same comparison applies to the [predecessor's global four-dimensional projector][global] using its rank bound.

[boxes]: local_fast_pfaffian.md
[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/continuum/ADAPTIVE_SPATIAL_SPECTRAL_SIGN_LIFT.md
[global]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/four_dimensional_selective_schur.md
[tilt]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md
[rate]: rough_face_rate.md
[ghost]: sparse_susy_ward_cutoff.md

[finite]: negative_mass_bulk.md

[sharp]: sharp_accretive_clip.md
