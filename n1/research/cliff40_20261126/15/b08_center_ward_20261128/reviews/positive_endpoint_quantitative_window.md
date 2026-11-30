# An explicit stiffness window for the original positive-endpoint Ward sign

Issue 149, Wilson–Majorana B08.3.4. Independent calculation by OpenAI Codex for Li Botao, input `98aa66a`. Fix the bare endpoint $m=1/2592$, $M=\log(1+m)$, $g^2=K/\log N$, $\beta=4/g^2$, $K>0$. All four unrestricted threshold limits in [(1) of the spin-weight calculation](positive_endpoint_threshold_weights.md) hold with
$$
 L_N=\lfloor\beta^{1/2048}\rfloor .
 \tag{1}
$$
In particular the original numerator and fitting determinant are positive throughout $u\to\infty$, $u\le L_N$. At the prescribed $t=N/3$, in the plane order $(B,E)$ for plus spin and $(E,B)$ for minus spin, the original projected diagonals and the two independent-history products satisfy
$$
 \frac{e^{Mt}}{g^2}G_{11}(t+j)\le C_m\beta^{-1/1536},\qquad
 \frac{e^{Mt}}{g^2}G_{22}(t+j)\le C_m\beta^{-1/1024},\qquad
 \frac{e^{2Mt}}{g^4Z_N^2}(|P(t)|+|\widehat\delta(t)|)
       \le C_m\beta^{-1/768}
 \tag{2}
$$
for $j=0,\pm1$ and sufficiently large $N$. The physical sign at $t$ still depends on the relative electric and magnetic weights.

The smallest eigenvalue at the same physical separation has the lower bound (8), and both original products may be restricted to $|E-M|\le 48/L_N$ with relative error at most $e^{-2N/L_N}$ in the units of (9) below. The true ground parity gap differs from $M$ by $o(1/L_N)$ in (10).

## Exponential tails of the divided clovers

On every fine field, changing the fermion spin seam in one coordinate changes the positive vacuum Pfaffian by a factor with log magnitude at most $C_mN^3e^{-MN}$. Indeed the [spatial-block expansion and winding trace](positive_endpoint_parity.md#the-two-temporal-spin-closures-on-a-fixed-gauge-field) work in the chosen direction after permuting the four Euclidean Clifford matrices. The remaining three directions keep arbitrary fixed real spin seams. At $m>0$ both orientations are positive. Therefore the all-antiperiodic gauge probability and the original one have density ratio bounded on both sides by $\exp[\pm C_mN^3e^{-MN}]$, also after normalization.

For each plaquette $p$ on the all-antiperiodic torus choose an incident direction as transfer time. Its multiplier $\exp[s(1-q_p)]$, $q_p=\tfrac12\operatorname{tr}U_p$, has physical expectation at most $(\beta/(\beta-s))^{3/2}$ for $0\le s<\beta$ by the [one-link transfer insertion, (3)–(4)][temporal]. With $s=\beta/2$ the original positive Wilson–Majorana law $\nu$ consequently satisfies
$$
 \sup_p\mathbb E_\nu e^{\beta(1-q_p)/2}
 \le 2^{3/2}e^{C_mN^3e^{-MN}}.                                    \tag{3}
$$
As $|\operatorname{Im}U_p|^2\le2(1-q_p)$, every rooted divided plaquette vector has a Gaussian tail uniformly in its site, plane and cutoff. Each fixed moment of each scaled clover leaf is bounded. In a ball of radius $H$, the union bound and integration of (3) give $\mathbb E_\nu\max_p |I-U_p|^2\le C_m\log(H+2)/\beta$, where $|I-U_p|^2=2(1-q_p)$ is the fundamental chord squared.

## Entropy per site and the two-plaquette comparison

Let $V=N^4$, and let $\mu$ be the pure Wilson probability at the same stiffness. The [canonical pressure bound (1)][pressure] and the flat thermal trace between $\|F(I,m)\|^N$ and $2^{6N^3}\|F(I,m)\|^N$ give
$$
 \left|V^{-1}\log(Z_m/Z_{\rm g})-V^{-1}\log\operatorname{Pf}_m(I)\right|
      \le C_m(\beta^{-1/15}+N^{-1}).
$$
The mean log Pfaffian has the same comparison error. To verify this, expand $\tfrac14\operatorname{Tr}\log(D_m^\dagger D_m)$ using $X=I-D_m^\dagger D_m/(m+12)^2$, a positive contraction of norm at most $\rho=1-m^2/(m+12)^2<1$. Truncate the series for $\log(I-X)$ at $J=\lceil C_m\log\beta\rceil$ with $\rho^J\le\beta^{-1}$. Its error per site is $O_m(\beta^{-1})$. A diagonal term of $X^j$ for $j\le J$ can be computed in a box with a guard of $2J+2$ edges about the root, compressing $X$ to the internal sites. In its sorted-coordinate tree frame each relevant link chord is bounded by $CJ^2\max_p|I-U_p|$, since the path relative to its tree legs fills at most $CJ^2$ plaquettes. The two compressed contractions differ in norm by at most $C_mJ^2\max_p|I-U_p|$, by the bounded-degree range-two stencil. Their $j$th powers differ by at most $j\rho^{j-1}$ times this difference. The localized trace is gauge invariant, and the spin seam can be trivialized on each such box. By (3) the summed per-site error is $O_m(J^2\sqrt{\log(J+2)/\beta})$. Using the positive field density and the exact entropy identity gives
$$
            V^{-1}H(\nu\mid\mu)\le C_m\beta^{-1/15}.                \tag{4}
$$

Take two scaled plaquette vectors, transported to a common site on paths of total length at most $CH$. Assume their marked sites and paths have diameter at most $CH$, with $H\le C_m(\beta^{1/2048}+\log\beta)$. Their color inner product under $\nu$ differs from its infinite-lattice Maxwell value by at most
$$
 C_m\big[\beta^{-1/128}(\log\beta)^2+
         (H+1)\beta^{-1/64}(\log\beta)^2\big].                     \tag{5}
$$
Here the Gaussian variables have the source covariance of the orthogonal projection onto exact two-cochains. Truncate both vectors by radial projection at $T=\sqrt{C_m\log\beta}$; by (3) and the Gaussian square tails the two mean truncation errors are at most $\beta^{-2}$ for a sufficiently large constant. The truncated scalar test $f$ has supremum at most $T^2$ and Lipschitz constant $CT$ in its two vector arguments.

Use open boxes of sides between $b$ and $2b$, $b=\lceil\beta^{1/64}\rceil$. The [pure open-box proof, (2)–(5)][pure] has these explicit log errors per site. On retained boxes the link logarithms are at most $R=Cb^4\sqrt{\log\beta/\beta}$ and the upper Taylor cost is $C(\beta R^3+R^2)$. On the boundary-clamped lower Gaussian region the logarithm bound is $b^7/\sqrt\beta$, so the lower Taylor cost is $C(b^{21}/\sqrt\beta+b^{14}/\beta)$. The boundary volume and determinant costs are $C(\log\beta+\log b)/b$. The discarded upper tail costs at most $e^{-Dv_Q\log\beta}$ on a box of volume $v_Q$, for $D$ selectable above 10, against a Gaussian normalization at least $e^{-7v_Q\log\beta}$. The Gaussian lower clamp has probability at least $e^{-Cb^3\log b}$ before subtracting the $C b^4 e^{-c b^6}$ extreme tail, as in that proof. Thus the raw pure numerator/denominator comparison error per site is bounded by $C\beta^{-1/64}\log\beta$.

In the numerator insert $s$ times the sum of all translates of $f$, for either sign of $s$, $|s|=\beta^{-1/128}$. Since $|s|T^2=o(1)$ the retained tail bounds are unchanged up to a fixed exponential in $v_Q$, absorbed in the preceding tail margin. Removing the translates crossing a box boundary costs $C|s|T^2(H+1)/b$ per site. On the remaining boxes each scaled physical plaquette vector differs from its linear curl after transport by $C\sqrt\beta(H+1)R^2$: the four leaves give the quadratic Taylor error and its transport contains at most $CH$ links, each at chord at most $CR$. The corresponding log error is at most $C|s|T\sqrt\beta(H+1)R^2$ per site.

For the Gaussian variables only the two selected face coordinates enter a translated linear test. Each face appears in at most a bounded number of translates regardless of the path lengths. The [Gaussian Lipschitz and finite-rank coupling proof][local] thus costs $C s^2 T^2$ per site in the log moment and $CT/\sqrt b$ in the difference between the averaged open and periodic Gaussian means; the missing translates cost again $CT^2(H+1)/b$. For the torus-to-infinite covariance, remove the ball of Fourier radius $N^{-1/2}$ about the singular point, costing $O(N^{-2})$ in the integral and Riemann sum. Outside that ball the bounded curl-projection multiplier with an offset phase has derivative at most $C(\sqrt N+H)$; using cells of mesh $2\pi/N$ and slightly enlarging the removed ball gives covariance error $O(N^{-1/2}+H/N)$. Coupling the two finite lists by square roots of their covariance costs $CT(N^{-1/2}+H/N)^{1/2}$ in the test mean. Indeed $\|A^{1/2}-B^{1/2}\|\le\|A-B\|^{1/2}$ for nonnegative covariance matrices, by operator monotonicity of the square root in both directions.

Apply the entropy inequality to both signs of $s$ and use translation invariance. The remaining errors in the one-copy mean are bounded by the preceding translation and Taylor errors divided by $|s|$, the raw pure comparison and (4) divided by $|s|$, and $C|s|T^2$ from the Gaussian moment. With the stated $b,s,H,T$ these bounds give (5).

## The physical inverse with its time-decay factor retained

For $u\le L_N+1$ choose an integer $H$ between $C_m(u+\log\beta)$ and $C_m(u+\log\beta)+1$, taking $C_m$ sufficiently large in this paragraph. For sink sites with maximum spatial coordinate displacement above $H$, the massive inverse has pure-spatial-axis decay at tilt $M/2$ on its largest coordinate. The weighted tail of the spatial sum of clover contractions, divided by $g^2$, is therefore bounded by $C_m e^{-Mu}\beta^{-2}$ after summing the shell multiplicities and using (3). The infinite free tail has the same bound.

For each remaining sink cut to a box of diameter $O(H)$ with a further guard of $H$ sites in every direction about source and sink. Cutting the inverse to this Dirichlet box costs $C_m H^3 e^{-MH/2}$ in the pointwise matrix element, both for the original torus and for the free infinite field. In the resolvent identity one leg joins a marked site to a boundary face at distance at least $H$, has single-axis tilt $M/2$, and the other inverse has norm at most $1/m$. The same massive tilt holds on open boxes by compression of the spatial/temporal hopping projectors. Increasing $C_m$ absorbs all resulting powers of $H$ in the desired tail estimate because $H$ grows at least linearly in both $u$ and $\log\beta$.

Inside this box work in the same tree frame as above. The change from flat in each of the three temporal matrix diagonals of $D_m$ costs $C_mH^2\max_p|I-U_p|$ in spatial operator norm. Between any two open sheets at time distance $v$, both inverses have norm at most $e^{-M|v|}/m$: the time-hop operator is a contraction on its complementary temporal spin blocks, and the spatial diagonal has real part at least $1+m$. Use the resolvent identity in these three diagonals. Each intermediate sheet gains $e^{-Mu}$ up to the one-hop constant, and there are at most $CH$ sheets. Thus the inverse difference on the two marked sites is at most $C_m H^3\max_p|I-U_p|e^{-Mu}$ within the box. In expectation the two divided clover factors multiply this by at most $C_m\sqrt{\log(H+2)/\beta}$ in place of the maximum, by Cauchy–Schwarz, (3) and the maximum estimate. Replacing the inverse leaves precisely the two rooted clover factors with a color-diagonal free inverse. Each leaf pair obeys (5). Summing at most $C H^3$ sinks gives, with $G^{(0)}_\sigma$ the original fixed-gap divided free Gram,
$$
 e^{Mu}\|G_\sigma(u)/g^2-G^{(0)}_\sigma(u)\|
 \le C_m H^3\left[
 \beta^{-1/128}(\log\beta)^2+(H+1)\beta^{-1/64}(\log\beta)^2
       +H^3\sqrt{\log(H+2)/\beta}\right]+C_m\beta^{-2}.             \tag{6}
$$

With (1) the right side is $O_m(\beta^{-12/2048})$, also at the two centered neighbors. Multiplication by $u^7$ still gives convergence to zero. The free leading diagonal is a positive constant times $e^{-Mu}u^{-4}$ in the limit, the smaller diagonal has two more inverse powers of $u$, and the two original Ward products have the strictly positive leading coefficients in the [threshold proof](positive_endpoint_threshold_weights.md). Consequently (6) transfers all four limits there, including the first-order correction to the quotient. Interpolating the logarithm of each positive physical diagonal between this explicit $L_N$ and $\lfloor N/2\rfloor$ as in that proof gives (2).

## Quantitative lower bound and spectral width at physical separation

Let $L=L_N$. For the following congruences multiply the smaller plane column and row by $L$, leaving the larger plane unchanged. By the [radial weights (3)](positive_endpoint_threshold_weights.md#the-two-squared-spin-amplitudes-at-threshold), the congruence of $L^4e^{ML}G_\sigma(L)/g^2$ tends to a positive common factor times the first matrix below. The congruence of $L^5e^{ML}[G_\sigma(L)-e^MG_\sigma(L+1)]/g^2$ tends to the same factor times the second matrix. Indeed each free spectral integrand in this difference has the extra factor $1-e^{-(E-M)}=r+O_m(r^2)$ near threshold. Its three radial moments therefore increase by one degree. Formula (6) transfers both matrices, because the largest error amplification in either congruence is $L^7$. With $h=\sinh M$ the matrices and their generalized characteristic equation are
$$
 \begin{pmatrix}1&2/h\\2/h&5/h^2\end{pmatrix},\qquad
 \begin{pmatrix}4&10/h\\10/h&30/h^2\end{pmatrix},\qquad
 h^2\det\!\left[
 \begin{pmatrix}4&10/h\\10/h&30/h^2\end{pmatrix}
 -x\begin{pmatrix}1&2/h\\2/h&5/h^2\end{pmatrix}\right]
 =x^2-10x+20.                                                        \tag{7}
$$
The first matrix is positive definite. Its generalized largest slope against the second is $5+\sqrt5<8$. Uniformly in every nonzero source direction $v$, the one-step ratio $e^M v^*G_\sigma(L+1)v/(v^*G_\sigma(L)v)$ is therefore at least $e^{-8/L}$ for sufficiently large $N$. The scalar positive transfer moment has nondecreasing consecutive ratios by Cauchy–Schwarz in its spectral sum. At $L$ the first matrix in (7) gives a lower bound $c_m g^2e^{-ML}L^{-6}I_2$ in the original plane coordinates. Multiplying the consecutive ratios gives, in positive matrix order,
$$
 G_\sigma(u)\ge c_m g^2 e^{-Mu}L^{-6}
          \exp[-8(u-L)/L]I_2,\qquad L\le u\le\lfloor N/2\rfloor.    \tag{8}
$$

At $t=N/3$ write $\lambda$ for the smaller of the two physical least Gram eigenvalues. Put $d=\lfloor N/6\rfloor-2$. For each unit $v$ and $u=t,t\pm1$, the positive spectral weight at gap $u$ with $E>M+48/L$ is bounded by $e^{-48d/L-Md}v^*G_\sigma(u-d)v$. The weight with $E<M-48/L$ is bounded by $e^{-48d/L+Md}v^*G_\sigma(u+d)v$. Both shifted times are between disjoint transfer cuts and at most $N/2$. The exact sheet bound $G_\sigma(u\pm d)\le C_m g^2 e^{-M(u\pm d)} I_2$ therefore bounds the combined tail by $C_m g^2e^{-Mu-48d/L}$. Polarization or Cauchy–Schwarz in the same restricted positive measure controls each ordered plane entry. Telescoping each product in its two independent integrated histories, with $Z_N$ the original thermal partition, gives by (8)
$$
 \frac{|P-P_{|E-M|\le48/L}|+
        |\widehat\delta-\widehat\delta_{|E-M|\le48/L}|}
      {(Z_N\lambda)^2}
 \le C_m L^{12}\exp[(16t-48d)/L]\le e^{-2N/L}                      \tag{9}
$$
for sufficiently large $3\mid N$, since $16/3-48/6=-8/3$. The four plane weights within this explicit interval still enter the sign test. [Exact exponent and slope audit](check_threshold_weights.py)

## Terminal class observations in the original October transition

On either independent history one may observe any word of edge-disjoint terminal plaquette bits of the [actual October kernel](october_class_bits.md). For its terminal stiffness $z$ and the mask $\mathbf1_{\{\cos(2k\theta)\ge0\}}$ at plaquette class angle $\theta$, take
$$
 k\ge\left\lceil8+2z+40\log_2 N+2N/L\right\rceil .
$$
For $K'$ marked plaquettes the original shared-tag likelihood divided by $2^{-K'}$ differs from one by at most $a=2^{-53}N^{-316}2^{-16N/L}$ on every fine field. Indeed the character tail in the cited calculation is bounded by $16\,2^{-8k+8}/[15(2k-1)^3]$ in each one-bit absolute probability. The additional $2N/L$ in $k$ supplies $2^{-16N/L}$ before multiplying the $K'\le N^4$ factors. Both the shared-tag average and all preceding normalized October steps preserve the pointwise bound.

The unrestricted positive gauge probability after conditioning is within relative density $2a/(1-a)$ of the original. Use the original point source if the word breaks translation invariance. Its ordered plane contractions at $u=t,t\pm1$ obey $C_m N^{3/2}e^{-Mu}$ on every fine field, since only the summed sink carries the spatial square-root volume and the middle sheet inverse has bound $e^{-Mu}/m$. Each normalized row therefore changes by at most $C_m aN^{3/2}e^{-Mt}$. Taking two independent word-conditioned histories, possibly with different words, changes the sum of absolute differences of their vacuum-normalized original products by at most $C_m aN^3 e^{-2Mt}$. In units of $\lambda^2$ this is bounded by
$$
 C_m aN^3g^{-4}L^{12}e^{16t/L}\le e^{-5N/L}.
$$
Here $16\log 2-16/3>5$, for instance $\log 2=2\sum_{j\ge0}3^{-(2j+1)}/(2j+1)>2/3$. This transfers (9), with both explicitly bounded errors, to the approximation of the two word-conditioned physical products by their original unrestricted band contributions.

## Upper rate for the true even–odd ground energy difference

Let $\Lambda_+,\Lambda_-$ be the largest original transfer eigenvalues in even and odd Fock parity on the spatial torus of side $N$. Together with the [one-sheet energy shift](../physical_period/positive_endpoint_slice_shift.md#spatial-curvature-on-one-time-slice),
$$
 \liminf_N \beta\bigl(\log(\Lambda_+/\Lambda_-)-M\bigr)
 \ge \frac1{4(1+m)},\qquad
 \lim_N L_N\bigl(\log(\Lambda_+/\Lambda_-)-M\bigr)=0 .             \tag{10}
$$

Use an even temporal length $n=2\lceil N^5/2\rceil$ and fix any $A>0$ and $l=\lfloor A L_N\rfloor$. The estimates (3)–(7) hold at $l,l+1$ on these rectangles. For clarity, the cost of switching an individual spatial spin seam in the winding trace is now $C_m nN^2e^{-MN}=o(1)$. Switching the time seam costs $C_m N^3e^{-Mn}$. The cubic pressure bound used in (4) compares the same spatial Hilbert operators at each time step and obtains the per-spatial-site form cost $C_m\beta^{-1/15}$. Raising to the $n$th trace power and dividing by $nN^3$ leaves this cost unchanged; the log Fock-dimension term becomes $6\log2/n$. The auxiliary pure partitions use the open-box proof on rectangles, dividing each period independently into sides between $b$ and $2b$. All boundary costs are proportional to $nN^3/b$ and the maximum Fourier spacing stays $2\pi/N$. Thus the entropy, maximum, Gaussian comparison, spatial sum and cut errors in (3)–(6) still hold. For $u\le A L_N+1$ the powers in (6) are the same with constants depending on $A$, so multiplication by $l^7$ still gives a vanishing error.

Use just the one-slice magnetic mark in the plus spin projection. Its leading entry at $l$ in (7) is bounded below by $c_m g^2e^{-Ml}l^{-4}$. Its relative one-step loss, multiplied by $l$, tends to $4$ by the two upper-left entries of (7). For any fixed $\eta>0$ the consecutive-ratio inequality thus bounds its midpoint value below by $c_m g^2 l^{-4}\exp[-Mn/2-(4+\eta)n/(2l)]$ for all sufficiently large $N$. The [bounded odd magnetic insertion](ordered_magnetic_norm.md#separated-magnetic-correlation) at the midpoint has spectral weights $\sqrt{w_iw_j}$ where $w_i=\lambda_i^n/\operatorname{Tr}(T^n)$ and the two states have opposite parity. On the pairs with $i$ even, $j$ odd, Cauchy–Schwarz over the squared matrix elements bounds their contribution by $C\sqrt{p_+(n)p_-(n)}$. Indeed the sums with $w_i$ and $w_j$ are bounded by the respective parity weights times the uniform row and column norm bounds. The opposite pairs obey the same inequality. Consequently
$$
 p_-(n)\ge c_m g^4 l^{-8}\exp[-Mn-(4+\eta)n/l].
$$

The converse trace bound is $p_-(n)\le(\Lambda_-/\Lambda_+)^{n-1}\operatorname{Tr}(T)/\Lambda_+$. Its one-step prefactor has log at most $C_m(1+\beta)N^3$. To see this, normalize each Wilson convolution by $k(I)=1$, where $k(U)=e^{-\beta(1-\operatorname{tr} U/2)}$. Its trace on the complete link space is one per bond. The spatial multiplier $vF_m$ lies between $e^{-C_m(1+\beta)N^3}I$ and $e^{C_m N^3}I$ by the [positive canonical Fock formula (2)][fock]: the occupation eigenvalues have log bounded by $C_m N^3$ and the pair generators and their negatives have norm at most $C_m N^3$. The full Fock dimension is $2^{6N^3}$, so the upper multiplier bounds the physical trace by $e^{C_m N^3}$. For the even top test the equivalent ordering $K^{1/2}(vF_m)K^{1/2}$ on the even constant gauge wavefunction tensored with the singlet Fock vacuum. The constant eigenvalue of each bond convolution is $\int k\,dU\ge e^{-2\beta}$, giving $\Lambda_+\ge e^{-C_m(1+\beta)N^3}$. The exchange of transfer order preserves the nonzero spectrum in this parity and gauge sector.

Combining the two parity weight bounds yields
$$
 \log(\Lambda_+/\Lambda_-)\le M+(4+\eta)/l+
 O_m\!\left(\frac{(1+\beta)N^3+|\log g|+\log(l+1)}{n-1}\right).
$$
After multiplication of the excess by $L_N$ the last term tends to zero. First send $N\to\infty$, then $\eta\downarrow0$ and $A\to\infty$. The lower bound in (10) completes the limit.

[temporal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
[local]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_spatial_curvature_law.md
[fock]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md
