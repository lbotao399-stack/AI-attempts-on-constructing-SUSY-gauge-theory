# The negative Ward sign from four unmixed clovers at a single time

Wilson–Majorana B08.3.3, [issue 107][issue]. Take $3\mid N$, $N\ge36$, $t=N/3$ and $j=t-1$ on the original thermal torus. The single-time test uses the numerator $P$ divided by the two signed vacuum factors, one from each independent history. In spin $+$ write $A_+=G_{+,EE}(j)$ for the electric norm; in spin $-$ write $A_-=G_{-,BB}(j)$ for the magnetic norm. Write $D_\sigma(l),U_\sigma(l)$ for the respective dominant and other unmixed clover readings at time $l$, with $D_\sigma(j)=A_\sigma>0$. All four input norms use the same physical vacuum and clover normalization. [November QCD marker][qcd] · [Chiral SU(5) normalized mark][su5]

## Finite-period inequality

Let $u_\sigma=U_\sigma(j)/A_\sigma$, $R_\sigma=A_{-\sigma}/A_\sigma$ and $\theta=2/(N-2j)$. The two dimensionless bounds computed at that clock are
$$
 s_\sigma=(R_\sigma u_{-\sigma})^\theta,\qquad
 v_\sigma=u_\sigma^{1-\theta}R_\sigma^\theta .
$$
Require $s_\sigma<1$ in both spins. Omitting the spin label within each expression, define the lower bounds
$$
 X=\frac{1-s^2}{2}-u-v,\qquad Y=1-s-u .
$$
If all four are positive, then
$$
                \frac{-P}{A_+A_-}\ge\frac{X_+Y_-+X_-Y_+}{4}>0 .       \tag{1}
$$
This uses the four original norms at $j$ alone. In particular the ratios $R_\sigma$ retain the physical relative normalization of the two spins.

For the proof, [thermal adjunction][transfer] gives $D_\sigma(N-j)=U_{-\sigma}(j)$ and $U_\sigma(N-j)=D_{-\sigma}(j)$. Log convexity between $j$ and $N-j$ gives
$$
 D_\sigma(j+2h)/A_\sigma\le s_\sigma^h\quad(h=1,2),\qquad
 U_\sigma(j+2)/A_\sigma\le v_\sigma .                                 \tag{2}
$$
In the positive spectral space at $j$, divide the dominant and minority source vectors $d,m$ by $\sqrt{A_\sigma}$, so $\|d\|^2=1$, $\|m\|^2=u$. For oriented energy $E$ an advance of two lattice steps multiplies the Gram weight by $X_0=e^{-2E}$. Write $L=1-\langle d,X_0d\rangle$ and $V=u-\langle m,X_0m\rangle$. Then $L\ge1-s$, $u-v\le V\le u$, and (2) gives
$$
 \|(1-X_0)d\|^2\le2L-1+s^2 .
$$
The full early-minus-late difference in dominant units is $x=L+V+2\operatorname{Re}\langle(1-X_0)d,m\rangle$. That of dominant minus minority is $y=L-V$. Thus $y\ge Y$, and completing the square yields
$$
 x\ge L+u-v-2\sqrt{u}\sqrt{2L-1+s^2}
   = X+\frac12\left(\sqrt{2L-1+s^2}-2\sqrt u\right)^2 .
$$
The [original two-spin identity][spin] is $-4P/(A_+A_-)=x_+y_-+x_-y_+$, since the original centered difference is half the late-minus-early difference and the electric diagonal changes role between spins. This proves (1) without measuring a time derivative or a mixed entry.

For example suppose $p\ge1$, $u_\sigma\le C N^{-p}$ and both $R_\sigma$ are bounded, with constants independent of $N$. Then $v_\sigma=O(N^{-p})$. Also $s_\sigma\le(C' N^{-p})^\theta$ and $N\theta\to6$. Both $N X_\sigma/\log N$ and $N Y_\sigma/\log N$ have liminf at least $6p$. Consequently
$$
              \liminf\frac{-N^2P}{A_+A_-(\log N)^2}\ge18p^2 .         \tag{3}
$$
More generally the same conclusion holds with $p$ replaced on the right by $p-\xi$ when $R_\sigma\le C N^\xi$ and $0\le\xi<p$. This follows by using $s_\sigma\le(C'N^{-(p-\xi)})^\theta$ and $N^{\theta(p+\xi)}\to1$ in the upper bound for $v_\sigma$.

## Normalized mass on the physical cap

Take any mass on $|m|\le 1/2592$ at $g^2=K/\log N$ for one fixed $K>0$. Suppose the four earlier readings satisfy bounded $R_\sigma$ and $u_\sigma\le C/N^2$. The lower bound for both losses $L_\sigma$ is $(12-o(1))\log N/N$. The same mixed entry appearing in the proof of (1) has absolute early-minus-late difference at most $\sqrt{2u_\sigma L_\sigma}$ in dominant units, and the corresponding minority difference is at most $u_\sigma+v_\sigma$. Both cost $O(1/N)$.

The [full-cap transfer band][fullband] bounds each separate projected norm at $j$ below by $c g^2 e^{-CN}$. Its thermal bound at a fixed disjoint clock $l_0$ is polynomial in $N$. Thus log convexity supplies the positive constant in
$$
 c'\le [D_\sigma(j)/D_\sigma(l_0)]^{1/(j-l_0)}
       \le D_\sigma(t)/A_\sigma\le1 .
$$
The upper bound follows from (2) by convexity. At $t$, the minority norm in the same units is at most $u_\sigma^{1-\theta/2}R_\sigma^{\theta/2}$, and the mixed entry costs its square root. Thus the full norm $p_\sigma(t)$ satisfies $c''\le p_\sigma(t)/A_\sigma\le1+o(1)$.

Let $Q_\sigma$ be the original real electric–full reading and $\partial$ the centered derivative at $t$. The negative doubled derivatives of $p_\sigma$ in dominant units are $L_\sigma+O(1/N)$. Those of $Q_+,Q_-$ in their respective dominant units are $L_++O(1/N)$ and $O(1/N)$. Substitution into the two physical products gives
$$
 \frac{2P}{A_+A_-}=-L_+L_-(1+o(1)),\qquad
 \frac{\widehat\delta}{A_+A_-}
     =\frac{p_-(t)}{A_-}L_+(1+o(1)).
$$
In particular the signed denominator is positive eventually and
$$
                \liminf\frac{-N P}{\widehat\delta\log N}\ge6 .         \tag{4}
$$
The common scale of the four readings cancels in both products.

On every [strict subpole strip][mid] $-b/\beta\le m\le0$, $b<b_{\rm pole}$, (4) still holds if $u_\sigma\le C(\log N/N)^2$. Here $\beta=4/g^2$ and $b_{\rm pole}$ is the Wilson one-loop coefficient. In (2) the extra $\log\log N$ in $\log u_\sigma$ does not alter the lower coefficient $12$. For an upper bound on $L_\sigma$, use the forward-band floor at $j$ in [the all-period proof][mid] with $R=2\lfloor c\beta^{1/64}/2\rfloor$. The backward chord from $l_0$ supplies
$$
 \log[D_\sigma(j+2)/A_\sigma]
    \ge-64/R-O((\log N+\log R)/N).
$$
Hence $L_\sigma=O(1/R)$ and the mixed difference costs $O(\log N/(N\sqrt R))=o(\log N/N)$ even at the larger minority ratio. Now $p_\sigma(t)/A_\sigma\to1$ as well. The two product estimates and (4) follow as before.

The [compact estimate (4)][cap] gives $u_\sigma\le C/(N d)^2$ and bounded $R_\sigma$ for its reference at $m=-d$. Thus constant-factor comparison of these three single-clock ratios would suffice on the actual fixed endpoint $d=1/2592$ for (3) and (4), and at $d=b/\beta$ for (4). The gauge-integrated comparison and the finite prefix on the common coupling family are open. At $N=36$ sufficiently weak coupling instead yields a positive compact-limit numerator throughout the physical cap.

The [all-period auxiliary-face certificate](ward_four_reflected_diagonals.md) evaluates (1) at $m=-1/2$. The [propagated clover bounds](subpole_clover_norms_and_ward_clock.md) apply directly to the four physical diagonals on the strict strip.

## Necessary minority current on a regular tuned trajectory

Use the original mass prescription at $t=N/3$ and its four diagonals at $j=t-1$ throughout. The [full-cap fixed-band theorem][fullband] gives $A_+,A_->0$ at sufficiently large cutoffs. On a sequence of regular bare masses ($\widehat\delta\ne0$) with $N|P/\widehat\delta|$ bounded, put $u=\max_\sigma U_\sigma(j)/A_\sigma$. At every such sequence on the full physical bare cap,
$$
              \liminf_{N\to\infty}\left[\frac{N u}{6\log N}+\frac{|\log(A_+/A_-)|}{\log N}\right]\ge1.                 \tag{5}
$$
On a fixed strict subpole strip one has the stronger condition
$$
              \liminf_{N\to\infty}\left[\frac{N u}{4R\log N}+\frac{|\log(A_+/A_-)|}{\log N}\right]\ge1,\qquad
 R=2\lfloor c\beta^{3/56}/2\rfloor .                                        \tag{6}
$$
Here $c>0$ is chosen once, small enough for the four signed scalar bounds at lags $4R,8R$ in [the physical-cut calculation](subpole_clover_norms_and_ward_clock.md#original-slopes-and-products-at-the-physical-cut). In particular the physical residual requirement $N|P/\widehat\delta|\to0$ imposes (5) and, in its domain, (6).

To violate either bound, its bracket must stay below $1-\epsilon$ for some $\epsilon>0$ along a subsequence. Pass to a further subsequence where $|\log(A_+/A_-)|/\log N\to\xi<1$. Then $u\le C\log N/N$ with $C<6(1-\xi)$ for (5), or $u\le C R\log N/N$ with $C<4(1-\xi)$ for (6). Within a spin use the normalized dominant and other vectors $d,m$ at $j$ from (2). Split the two-step decrease into its two nonnegative spectral multipliers $T=(1-e^{-2E})_+$ and $S=(e^{-2E}-1)_+$, where the subscript takes the positive part. Write $L^+=\langle d,Td\rangle$. Thermal interpolation, with opposite-spin norm ratio at most $N^{\xi+o(1)}$, gives
$$
 L^+\ge 1-\langle d,e^{-2E}d\rangle
    \ge 1-[U_{-\sigma}(j)/A_\sigma]^{2/(N-2j)}
    \ge [6(1-\xi)-o(1)]\log N/N .                                                \tag{7}
$$
Indeed $\log R=O(\log\log N)$, and $N/(N-2j)\to3$. A reverse energy of magnitude $z$ carries the opposite-spin weight times $e^{-(N-2j)z}$. Since $(e^{2z}-1)e^{-(N-2j)z}\le2/[e(N-2j-2)]$, the reverse cost of $d$ is at most $O(1/N)U_{-\sigma}(j)/A_\sigma=o(\log N/N)$. For the minority source split at $z=12\log N/N$. Below the split, $S\le C'\log N/N$ and its norm squared at $j$ is at most $u$. Above it the product of $S$ with the reverse factor costs at most $N^{-4+o(1)}$ times $A_{-\sigma}/A_\sigma$. Both bounds are $o(\log N/N)$. The reverse cost of $d+m$ is at most twice the sum of the two individual costs.

On the full cap $0\le T\le1$ gives $\langle m,Tm\rangle\le u$. On the strict strip [the two short-clock readings](subpole_clover_norms_and_ward_clock.md#original-slopes-and-products-at-the-physical-cut) give $U_\sigma(8R)/U_\sigma(4R)\ge e^{-3}$. Log convexity implies $U_\sigma(j+2)/U_\sigma(j)\ge e^{-3/(2R)}$ at every $j\ge8R$. Since $T=1-e^{-2E}+S$, this yields $\langle m,Tm\rangle\le (3/2)u/R+o(\log N/N)$. By (7), the ratio $\langle m,Tm\rangle/L^+$ has limsup at most $C/[6(1-\xi)]$ on the full cap and $C/[4(1-\xi)]$ on the strip.

Choose a fixed $r<1$ strictly above the applicable limiting bound. In the positive form with multiplier $T$ the reverse triangle inequality gives
$$
 \langle d+m,T(d+m)\rangle\ge(1-\sqrt r)^2 L^+ .
$$
The difference of the two diagonal $T$ readings is at least $(1-r)L^+$. Restoring $S$ costs $o(\log N/N)=o(L^+)$ in each inequality. Thus the two actual decreases $x_\sigma,y_\sigma$ in (1) are bounded below by a fixed positive multiple of $L_\sigma^+$. They are also bounded in absolute value by a fixed multiple of $L_\sigma^+$, by the direct triangle inequality in the same form. Positivity of $x_\sigma$ gives $p_\sigma(j+2)\le p_\sigma(j)$, so log convexity bounds $p_\sigma(t)/A_\sigma\le(1+\sqrt u)^2$. The original two-spin identities now give constants $c_1,C_1>0$ with
$$
 -P/(A_+A_-)\ge c_1 L_+^+ L_-^+,\qquad
 |\widehat\delta|/(A_+A_-)\le C_1(L_+^++L_-^+).
$$
Division at any regular mass and (7) yield $N|P/\widehat\delta|\ge c_2\log N$ for a fixed $c_2>0$. This contradicts the assumed bounded physical mass and proves (5)–(6). The numerator estimate also excludes an exact simultaneous zero in this low-minority regime.

Human operator Li Botao. OpenAI Codex derived the reflected one-clock test, the mass bound and the necessary minority-current or spin-imbalance conditions (5)–(6). Internal OpenAI Codex reviewers scope_review and transfer_review checked the finite square estimate and the normalized-mass proof, respectively. The latter reviewer checked both tradeoffs and the reverse-energy split. [Exact two-orientation checks](check_subpole_midpoint_current_rates.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md#opposite-orientations-in-one-physical-transfer-measure
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md#original-two-spin-algebra
[fullband]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/full_current_fixed_band.md#the-two-temporal-spin-normalizations
[mid]: subpole_midpoint_current_rates.md
[cap]: physical_cap_diagonal_comparison.md

The [Lean replay](WardMomentExtrema.lean) includes the forward Gram loss, the reflected square completion, and the final passage from a numerator floor and an absolute denominator ceiling to a lower bound on the regular quotient. The norm argument in the square completion is any real number whose square equals the minority norm squared. We checked all eleven printed declarations with Lean 4.19.0, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, and `lean --trust=0 WardMomentExtrema.lean`. Each lists only `propext`, `Classical.choice` and `Quot.sound`.
