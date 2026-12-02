# Separated Majorana sources in the clipped physical vacuum

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [2c842ca9][input]. The [curvature-reference calculation](curvature_reference_normalization_cost.md) identifies a large normalization cost at $m=-1/2592$. We instead use the original [clipped physical vacuum](separated_low_pairs.md), with the complete marked [November Grassmann source][qcd]. The clipping acts only on actual singular pairs of the original Wilson matrix. This gives an all-field locality bound and a summed, all-degree comparison on a growing family of signed terminal sources.

## Cancellation of the regular spectral factors

Let $H=\gamma_5D_m$ on the original $N^4$ thermal torus, $|m|\le1/2592$. Its eigenvalues $\lambda$ are real. The polynomial $\operatorname{Pf}(C\gamma_5(H-wI))/\operatorname{Pf}(C\gamma_5)$ squares to $\det(H-wI)$, so each eigenvalue, with its sign, has even multiplicity. Write $\lambda_i$ once per pair. Since $C\gamma_5$ is unitary, the clipped weight at threshold $4s$, $0<s\le1/4$, is
$$
 H_{4s}(U)=\prod_{i\ \mathrm{pairs}}\max(4s,|\lambda_i|).
$$
For ordered $2k$ physical rows $R$, denote their undivided, charge-normalized coefficient by $p_R$. In its original skew border replace the physical block by $C\gamma_5[H+i s(1-z)I]$. Multiply the resulting polynomial, keeping its original charge normalization, by
$$
 \prod_{\substack{i\ \mathrm{pairs}\\|\lambda_i|\ge s}}
 \frac{\lambda_i}{\lambda_i+i s(1-z)} .                                  \tag{1}
$$
This equals one at $z=1$. Every pole of (1) has modulus at least $\sqrt2$. The complete function is holomorphic on $|z|\le5/4$, even at a physical kernel.

The paired singular values of the deformed block are $|\lambda_i+i s(1-z)|$. On this disk they are at least $(\sqrt2-5/4)s$ when $|\lambda_i|\ge s$. For the remaining pairs they are less than $4s$. The exterior-power compression bound of [the cofactor proof](saturated_odd_source_locality.md) gives the product of all but $k$ of these paired singular values times $\sqrt{\det(RR^\dagger)}$. Each retained high factor cancels in modulus against (1). Each omitted high factor costs at most $[(\sqrt2-5/4)s]^{-1}$ after division by its clipped factor. Each omitted low factor costs $(4s)^{-1}$; a retained low factor costs at most one after that division. Thus on the outer circle the complete function is bounded by $H_{4s}(C/s)^k\sqrt{\det(RR^\dagger)}$. In particular its vacuum is bounded by $H_{4s}$ throughout the disk. Spectral projections are used only to choose scalar factors at fixed links.

For $|z|\le1/2$ the imaginary part of $H+i s(1-z)I$ is at least $sI/2$. Conjugation by the exponential of $\alpha$ times any real 1-Lipschitz site function changes the matrix by at most $8(e^\alpha-1)=s/4$ for $\alpha=\log(1+s/32)$. Its inverse in that weight has norm at most $4/s$. The onsite charge matrix commutes with the site weight. Each Wick contraction between rows supported on sets $X,Y$ therefore costs $(4/s)\|r_X\|\|r_Y\|e^{-\alpha\,\mathrm{dist}(X,Y)}$. The metric is the fine periodic graph distance, with all seam signs retained. Put $\theta=\log(5/4)/\log(5/2)$. Sum over pairings on the inner disk, apply three circles at one, and use $(\sum x_j)^\theta\le\sum x_j^\theta$ for nonnegative terms. With $\pi$ an unordered perfect pairing of the ordered source slots, this gives
$$
 \frac{|p_R|}{H_{4s}}\le (C/s)^k\prod_i\|r_i\|
 \sum_{\pi\ \mathrm{pairings}}
 \prod_{\{i,j\}\in\pi}\exp[-\theta\alpha\,\mathrm{dist}(\mathrm{supp}\,r_i,\mathrm{supp}\,r_j)] .
                                                                            \tag{2}
$$
This holds for dependent rows too. It applies to bounded field-dependent rows before integration.

A second bound avoids the number of pairings. Suppose the rows are in separate regions at mutual distance at least $b_0$, with $2h$ regions having odd counts. Orthonormalize within each region, restoring the original Gram volume afterward. On the inner disk let $F$ be the Wick covariance of these rows and $F_0$ its region-diagonal part. Both norms are at most $4/s$. For a random bipartition $I,I^c$ of the regions with independent fair labels, $F-F_0=4\,\mathbb E_I\,\mathbf1_I F\mathbf1_{I^c}$. The collective weighted inverse between the two unions thus gives $\|F-F_0\|\le(16/s)e^{-\alpha b_0}$. In $\operatorname{Pf}(F_0+u(F-F_0))$ each pairing crosses the boundary of each odd region at least once. The polynomial has a zero of order at least $h$ at $u=0$. On $|u|=e^{\alpha b_0}$ its modulus is at most $(20/s)^k$. Apply the maximum principle after dividing by $u^h$, restore the inner vacuum, and use three circles in $z$. The physical bound is
$$
 |p_R|\le H_{4s}(C/s)^k\sqrt{\det(RR^\dagger)}
                \exp(-\theta\alpha h b_0).                                \tag{3}
$$
There is no low-mode exceptional set in (2) or (3).

## The original signed normalization

On the compatible tori of the [strict subpole signed theorem][signed], let $\beta=4\log N/K$, $K>0$, $-b/\beta\le m\le0$ and $0<b<b_{\rm pole}$, where $b_{\rm pole}$ is the original one-loop coefficient. A box side in $[\sqrt\beta,2\sqrt\beta]$ must divide $N$ with an even quotient. There is a fixed $c_b>0$ such that at $4s=c_b/\beta$ the positive partition $Z_{\rm clip}(4s)=\int e^{-\beta E}H_{4s}$ satisfies
$$
 1\le Z_{\rm clip}(4s)/Z_m\le1+C_b e^{-c\beta^2}.
$$
This follows directly by taking the maximum over complementary degrees in the cited theorem. At $m>0$ choose $4s\le m$ and accretivity gives $H_{4s}=p$ on every field. At the fixed negative endpoint the [physical clipping pressure](physical_clipping_pressure.md) gives a different partition estimate.

In either controlled regime, (2)–(3) bound the integral of the absolute undivided coefficient in the original signed units. They also bound the estimator $p_R/H_{4s}$ on every sample from the clipped positive law. For the original six Ward readings the shared spatial normalization gives bounded row norms as in [the reference calculation](regular_reference_ward_moments.md). At $t=N/3$ both independent histories have minimum separation $t-1$. In the subpole interval the variance of the complete two-history estimator in clipped units is bounded by $C_b\beta^4\exp[-4\theta\alpha(t-1)]$ for either Ward determinant. Converting its mean to $Z_m^2$ units costs $(Z_{\rm clip}/Z_m)^2$. This complements the earlier [signed mean and its mass derivatives](separated_ward_mass_derivatives.md).

## The sum over every terminal blade, including physical marks

Use the [exact terminal kernel and contact](terminal_source_contact.md). Its fine-to-terminal side ratio is $L=3^j$, terminal side $M=N/L$ and number of terminal coordinates $2n=12M^4$. On each joint gauge history the transported fine mean for coordinate $i$ is a row of $B=L^{-1/2}Q_L$, supported in its own fine cell and of norm at most $L^{-1/2}$. Factor out the exact conditional contact exponential before summing blades. The remaining coefficient with terminal slots $J$ and any fixed ordered fine rows $R$ is precisely $p_{R,B_J}$, up to its ordering sign. Its constant coefficient is $p_R$.

Put $v=1/(Ls)$ and assume $Ls\ge1$. For a fixed cell the sum over all terminal cells of $\exp[-\theta\alpha\,\mathrm{dist}(\mathrm{cell},\mathrm{cell}')]$ is at most an absolute constant. The shell at sup-distance $d\ge1$ has at most $C(d+1)^3$ cells and fine separation at least $(d-1)L$. The twelve coordinates per cell multiply the bound by twelve. Thus the sum over unordered distinct terminal-coordinate pairs of their weights in (2), including $(C/s)L^{-1}$, is at most $Cnv$. Summing over ordered blades in the fixed basis means one term for each increasing subset $J$. Summing its matchings counts sets of disjoint unordered edges exactly once. Dropping disjointness bounds their total at degree $2j$ by $(Cnv)^j/j!$. Consequently on **every** history
$$
 \sum_{\substack{J\ne\varnothing\\\mathrm{terminal\ blades}}}|p_{B_J}|
       \le H_{4s}\,(\exp(Cnv)-1).                                        \tag{4}
$$

For $2k$ fixed fine physical marks, split each row into its restrictions to the disjoint cells. The vector of their norms has $\ell^2$ norm equal to the original row norm. In (2) the sum for a fine–fine pair is bounded by $C\|r_i\|\|r_j\|/s$ by the cell kernel's row and column sums. For a fine–terminal pair, summing over both cell labels and terminal coordinates costs at most $C\sqrt n\,\|r_i\|/(s\sqrt L)$ by Cauchy–Schwarz on the fine-cell profile. If $2h$ fine rows meet terminal rows, the resulting cost from all fine rows is at most $C_k s^{-k}(nv)^h\prod_i\|r_i\|$. Distinctness constraints on their terminal partners can be dropped in the upper bound. The remaining terminal pairs still sum to at most $\exp(Cnv)$. When $h=0$ the nonempty terminal blade requires at least one terminal pair. Summing the finitely many fine pairing patterns gives
$$
 \sum_{\substack{J\ne\varnothing\\\mathrm{terminal\ blades}}}|p_{R,B_J}|
 \le H_{4s}\,C_k s^{-k}\prod_i\|r_i\|
 \left[e^{Cnv}-1 + e^{Cnv}\sum_{\substack{1\le h\le k\\\mathrm{fine\ pair\ counts}}}(nv)^h\right].
                                                                            \tag{5}
$$
Arbitrary bounded gauge spectators and the original two broad clover rows are admitted. Positive normalized gauge transitions preserve the integrated bound by the triangle inequality. In original units integrate against $e^{-\beta E}/Z_m$ and retain the factor $Z_{\rm clip}(4s)/Z_m$.

In the strict subpole regime (4) tends to zero if $\beta M^5/N\to0$. This suffices also in (5) after multiplication by $s^k$ for fixed $k$ and bounded row norms. For the explicit family $M=2^j$, $L=3^{3j}$ and $N=2^j3^{3j}$, the smallest power of two at least $\sqrt\beta$ divides $N$ with even quotient for all large $j$. Here $nv=24\beta(16/27)^j/c_b$ and the *unrescaled* (5) tends to zero for every fixed $k$. The previous sufficient condition $nv^{2/3}/\beta^2\to0$ fails on this family because that quantity is a fixed positive multiple of $(16/9)^j\beta^{-4/3}$. This comparison preserves the actual conditional contact, two physical gauge histories when called for, and the complete marked source polynomial. The critical trajectory, nonzero physical odd continuum reading and the fixed negative Ward sign remain open.

[Exact replay](check_physical_clipped_source_locality.py). Distinct OpenAI Codex AI scope review and contributions by `transfer_review` on the spectral divisor, the region bipartition, the edge sum and the signed domain.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2c842ca9a2b84d9343d9da103dda82047238c995
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[signed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
