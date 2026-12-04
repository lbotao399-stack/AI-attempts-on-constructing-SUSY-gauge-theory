# Decay of both projected Ward currents on the strict subpole interval

Wilson–Majorana B08.3.3, [issue 107][issue], input `655b56d4`. Take the original zero-spatial-momentum electric–magnetic clover matrix $G_\sigma$ in each temporal spin $\sigma$, with the one-antiperiodic signed vacuum. The [November massive-QCD marker][qcd] transports the insertion times the density. The [chiral SU(5) marked reading][su5] divides it by the partition on the same history. Each matrix here has that normalization. Let $\beta=4/g^2=4\log N/K$ for fixed $K>0$, $3\mid N$, and $-b/\beta\le m\le0$ in the bare cap for a fixed $0<b<b_{\rm pole}$, where $b_{\rm pole}$ is the [Wilson one-loop coefficient][box].

For any $0<\gamma<b_{\rm pole}-b$ and fixed $L>0$, on every sufficiently large such period, at every integer clock $j$ from a fixed disjoint gap $l_0$ through $LN/\beta$,
$$
 G_\sigma(j+s)\preceq e^{-\gamma s/\beta}G_\sigma(j),
 \qquad 0\le s\le\lfloor N/2\rfloor-j,\quad s\ \text{integer}.           \tag{1}
$$
The order compares Hermitian forms on the original two-current plane. In particular, for the original centered time difference and $l_0+1\le t\le LN/\beta$,
$$
                  -\partial G_\sigma(t)\succeq\sinh(\gamma/\beta)G_\sigma(t).
                                                                        \tag{2}
$$
This applies to either spin separately and all complex electric–magnetic source directions. The physical cut $t=N/3$ is treated below.

## The signed fixed-band lower bound on every period

We give the period dependencies because [the projected-spectrum theorem][band] originally used compatible even tori. The [all-period conditional-box estimate][box] supplies the unmarked floor $W+\lambda D_0^*D_0\ge b_1/\beta$ for a strict $b_1>b$, and the exceptional absolute vacuum and marked cofactor estimates on all these tori. Here $W$ is the covariant Wilson half-Laplacian and $D_0$ the mass-zero Wilson operator. Restricting to the unmarked fields in the [two-sheet estimate (2)][sheet] therefore gives its bound $C_b\sqrt\beta$ in operator norm between fixed time sheets. Its scalar heat comparison uses the periodic one-dimensional heat kernel at arbitrary $N$. The complement cost a polynomial times $e^{-c_b\beta^2}$.

The [absolute-sea curvature law][curv] gives convergence in distribution to the local Maxwell curls. For the uniform moment bound, apply the [one-face transfer estimate][face] to the all-antiperiodic sea, rotating the chosen face to a temporal one. Its bound for the expectation of $\exp[\beta(1-q_P)/2]$ is $2^{3/2}$, with $q_P$ the normalized plaquette trace. The [comparison of the lifted spin seams][seam] uses a trace polynomial of degree $\lfloor(N-1)/2\rfloor$, since a closed walk shorter than $N$ has zero winding on every torus. Together with the all-period exceptional mass it changes the absolute law by $O(e^{-c_b\beta^2})$ in total variation on this logarithmic trajectory. Multiplication by the one-face bound $e^\beta$ on its integrand preserves uniform integrability of all fixed powers of the scaled curvature. These are the local moments used by the [filtered Wilson–Maxwell calculation][sheet]. Its periodized paths carry the original winding signs, and its unmarked parametrix and magnetic filter estimates now apply at every period.

For the unfiltered electric row at odd $N=2k+1$, let $T$ be the positive transfer, $P$ the commuting neutral projector and $D$ the endpoint differential of [the electric filter calculation][electric]. With the same contracted endpoint colors the Hilbert–Schmidt square is
$$
 \|D T^k P T^{1/2}\|_{\rm HS}^2
 =\operatorname{Tr}\big[(D T^k)P T P(D T^k)^*\big]
 =\operatorname{Tr}(D T^N P D^*).
$$
The differentiated end on each side is the end of an integer-step kernel. The extra undifferentiated transfer joins the remote ends. The smoothing and thermal-square bounds of the electric calculation thus apply to the same two local faces as at even $N$. Its spatial filter limit and the [magnetic filter limit][mag] give the fixed-gap matrix convergence for both spins, including electric–electric by subtraction from the full-source square.

At fixed $l_0$ the oriented transfer energy $E$ is chosen so that increasing the separation by $s$ multiplies each term by $e^{-sE}$. [The two-shell calculation][band] gives a positive-definite free matrix on a forward band $[d_a,a]$ for each fixed $a>0$, with $d_a>0$. Its moment argument uses only the two thermal bounds at $l_0,N-l_0$ and the fixed-gap limits just verified. In particular, replacing $e^{-E}$ by $e^{-\max(E,0)}$ in moment $h\ge1$ costs at most $Ch/[e(N-2l_0-h)]$ in divided-clover units. A continuous bump on the band passes to the limit by polynomial approximation on $[0,1]$. Thus uniformly over the mass interval, for each spin and all $l_0\le j\le \lfloor N/2\rfloor$,
$$
                  G_\sigma(j)\succeq c_a g^2 e^{-a(j-l_0)}I.            \tag{3}
$$
The constant and cutoff threshold may depend on fixed $a$. No shrinking-band rate is used here.

## Interpolation to the midpoint

For a unit direction $v$ in the current plane write $D(j)=v^*G_\sigma(j)v$. The matching-distance bound in [the all-period theorem][box] on every two-coordinate reading with bounded clovers gives, for $l=\lfloor N/2\rfloor$,
$$
 D(l)\le N^C e^{-\alpha(l-C)},\qquad
 \alpha=\log(1+(c_*-b)/\beta),\qquad b<c_*<b_{\rm pole}.               \tag{4}
$$
The two time sheets at that cut are at periodic distance at least $l-C$ and the full spatial sums cost a polynomial. The same reasoning bounds $D(j)\le N^C$ at every separated cut used here. Uniformly in $v,\sigma,m$ and $l_0\le j\le LN/\beta$, (3) gives
$$
 \liminf_{N\to\infty}\inf\frac{\beta}{N}\log D(j)\ge-aL .
$$
Take $a\downarrow0$ after the limit. Consequently $(\beta/N)\log D(j)\to0$ uniformly. At $l$, (4) instead gives $\limsup(\beta/N)\log D(l)\le-(b_{\rm pole}-b)/2$ by taking $c_*\uparrow b_{\rm pole}$. Positivity of the oriented transfer measure gives scalar log convexity. Its chord from $j$ to $l$ yields
$$
 \frac{1}{s}\log\frac{D(j+s)}{D(j)}
 \le\frac{\log D(l)-\log D(j)}{l-j}\le-\frac{\gamma}{\beta},
 \qquad 1\le s\le l-j .
$$
Testing every unit direction proves (1). Using the steps from $t-1$ to $t$ and from $t$ to $t+1$ proves (2).

## Quantitative clover comparison up to the full strict coefficient

The proof of [the uniform two-plane entry estimate][quant] can now use $b<b_{\rm pole}$ in place of $b<77/100$. Its comparison units are $G_\sigma/g^2$, with the massless infinite-volume Wilson–Maxwell clovers for $m\le0$. The following are the replacements in that proof.

* In the full signed Haar integration by parts, differentiate the undivided Pfaffian before restricting the resulting integrals. On unmarked fields the transformed inverse of [the two-sheet identity][sheet] factors through $(W+\beta^{-1}I)^{-1/2}$ on both sides, with the additional contact $-\lambda I$. The four-dimensional scalar heat diagonal bounds the individual inverse entries by $C_{b,K}$. A single-link Pfaffian derivative contains a bounded number of these entries. The exceptional two-coordinate cofactor costs at most $C_{b,K}\beta e^{-c_b\beta^2}$, including when the original Pfaffian vanishes.
* The uniform absolute face moments above bound the local curl and link equations of [the rooted Hodge calculation][hodge]. Its straight two-face sign uses [axis reflection at either parity][ref] on the all-antiperiodic closure. The seam and exceptional errors are bounded by $C_{b,K}[N^3\beta e^{-c_bN/\beta}+e^{-c_b\beta^2}]$. The original paths of length at most $O(\beta^{1/4})$ fit inside the torus at every fixed $K$. Thus the discrepancy for centered pairs at displacement $z$, $|z|\le\beta^{1/4}/8$, is bounded by
$$
 C_{b,K}\big\{[\beta^{-1/2}\log(2+\beta)]^{2/3}
             +\beta^{-1/2}(1+|z|)^2\log(2+\beta)\big\}.
$$
  [Centered planes and mixed orientations](spatial_window_ward_mass.md)
* In the two-ended filtered inverse the only nonlocal inverse input is the $C_b\sqrt\beta$ bound between time sheets derived above. At filter radius $H=\lfloor\beta^{1/12}\rfloor$, equations (5)–(7) of [the full spatial proof][quant] therefore bound each low row by $C_{b,K}\beta^{-1/8}$; both $H^{-3/2}$ and $(\beta^{-1/2}H^3)^{1/2}$ have this power. The corresponding high-row remainder $\beta^{-1/2}H^4$ is at most $\beta^{-1/6}$. All logarithms in the other terms have the spare powers verified in that calculation.

Consequently the absolute entry discrepancy is at most $C_{b,K}\beta^{-1/8}$ in each projected plane, uniformly at disjoint lags through the midpoint. At any integer $R\to\infty$ with $R=o(\beta^{1/64})$, the error at $R,R\pm1$ times $R^8$ tends to zero. The mass and determinant expansion of [the full spatial proof][quant], with $R^4|m|\to0$ on the present strip, yields the short-distance calibration for the signed-vacuum-normalized two-history numerator $P$ and denominator $\widehat\delta$
$$
                   R^4\big(P(R)/\widehat\delta(R)-m\big)
                         \longrightarrow 21/2 .
$$
At $R=2\lfloor c\beta^{1/64}/2\rfloor$, choose the fixed $c>0$ small enough for the three strict matrix inequalities of [the explicit two-plane band][narrow]. Their rescaled entry error is bounded by $C_{b,K}c^8$. Propagating the resulting band $[1/(8R),32/R]$ gives
$$
 G_\sigma(j)\succeq c_{b,K}g^2R^{-8}\exp[-32(j-R)/R]I,
 \qquad R\le j\le\lfloor N/2\rfloor .
$$
Thus (1),(2) hold on the entire strict subpole interval through $j=o(NR/\beta)$. More explicitly, through $j\le LNR/\beta$ the lower logarithmic rate at speed $N/\beta$ is at least $-32L$. The same midpoint chord proves (1),(2) for $0<\gamma<b_{\rm pole}-b-64L$. At clocks below $R$ use (3). The limit $21/2$ concerns the bare Ward quotient at short separation. Equation (1) controls both current planes at larger separations.

## Four readings at the physical cut

Now put $t=N/3$, $j=t-1$. Use the [physical cap spin dictionary][cap]. Let $D_+(j),D_-(j)$ be respectively the electric diagonal in spin $+$ and the magnetic diagonal in spin $-$. Write $U_\sigma(j)$ for the other diagonal in that spin. Suppose that on one running family both pairs of readings satisfy, for a constant $\kappa<(b_{\rm pole}-b)/2$,
$$
 \liminf_{N\to\infty}\frac{\beta}{N}\log D_\sigma(j)\ge-\kappa,
 \qquad \frac{U_\sigma(j)}{D_\sigma(j)}\longrightarrow0 .       \tag{5}
$$
The first condition concerns absolute signed-vacuum units. Equation (4) at $j$ already requires $\kappa\ge(b_{\rm pole}-b)/3$.

For each $0<\gamma<3(b_{\rm pole}-b)-6\kappa$ and $\Gamma>3\kappa$, restrict each spin's positive matrix-valued transfer measure at $j$ to $\gamma<\beta E<\Gamma$. The physical midpoint controls the discarded low energies, including negative energies. For $h=0,1,2$, their positive matrix contribution at $j+h$ is bounded by $e^{(l-j-h)\gamma/\beta}G_\sigma(l)$, where $l=\lfloor N/2\rfloor$. The contribution from $\beta E\ge\Gamma$ is bounded by $e^{-(j+h-l_0)\Gamma/\beta}G_\sigma(l_0)$. Dividing both bounds by the dominant $D_\sigma(j)$ gives respective upper logarithmic rates at speed $N/\beta$ of
$$
 \kappa-(b_{\rm pole}-b)/2+\gamma/6<0,\qquad \kappa-\Gamma/3<0.
$$
The bounds apply to every quadratic form on the plane. They use only the first condition in (5). The derivative $-\beta\partial G_\sigma(t)$ multiplies the measure at $j=t-1$ by $\beta(1-e^{-2E})/2$. On the retained interval this lies between $\gamma-o(1)$ and $\Gamma$. The two discarded contributions are $o(D_\sigma(j))$ in this derivative, since their measures at both $j,j+2$ are exponentially small. The resulting matrix form bounds are
$$
 (\gamma-o(1))G_\sigma(j)-o(D_\sigma(j))I
 \preceq-\beta\partial G_\sigma(t)
 \preceq\Gamma G_\sigma(j)+o(D_\sigma(j))I .                         \tag{6}
$$

Write $A_\sigma=-\beta\,\partial D_\sigma(t)/D_\sigma(j)$. By (6) its limiting values lie between $3(b_{\rm pole}-b)-6\kappa$ and $3\kappa$. On the retained interval the multiplier for the derivative is bounded. Hence the minority derivative in units $D_\sigma(j)/\beta$ is $o(1)$ by (5), and the real mixed derivative in the same units is $o(1)$ by Cauchy–Schwarz. Also $e^{-E}=1+O(1/\beta)$ there, so at $t$ the full-source norm divided by $D_\sigma(j)$ tends to one.

For the full-source square $p_\sigma$ and its real electric–full entry $Q_\sigma$, $p_\sigma(t)/D_\sigma(j)\to1$. In spin $+$ the derivative of $Q_+$ agrees with that of $D_+$ to $o(D_+(j)/\beta)$. In spin $-$ it is the derivative of $p_--Q_-$ that agrees with that of $D_-$. The [original spin identities][spin] give
$$
 \frac{\beta^2 P}{2D_+(j)D_-(j)}=-A_+A_-+o(1),\qquad
 \frac{\beta\,\widehat\delta}{2D_+(j)D_-(j)}=A_++o(1).
$$
Thus under (5) the numerator is eventually strictly negative, the denominator strictly positive, and
$$
 3(b_{\rm pole}-b)-6\kappa\le
 \liminf\frac{-\beta P}{\widehat\delta}\le
 \limsup\frac{-\beta P}{\widehat\delta}\le 3\kappa .                  \tag{7}
$$
At $\kappa=(b_{\rm pole}-b)/3$ this forces $\beta P/\widehat\delta\to-(b_{\rm pole}-b)$.

Even a fixed minority fraction suffices for the numerator alone. Let $r$ bound the limsup of $U_\sigma(j)/D_\sigma(j)$ in both spins. If $3\kappa r<3(b_{\rm pole}-b)-6\kappa$, choose $\gamma,\Gamma$ as above with $\Gamma r<\gamma$. The full squared norm at $j$ is at least $(\sqrt{D_\sigma(j)}-\sqrt{U_\sigma(j)})^2$. By (6) the liminf of its negative slope in units $D_\sigma(j)/\beta$ is at least $\gamma(1-\sqrt r)^2$, and the liminf for the dominant-minus-minority slope is at least $\gamma-\Gamma r$. The spin identity expresses $-P$ as the sum of the two products of a full slope with the opposite dominant-minus-minority slope. Thus
$$
 \liminf\frac{-\beta^2 P}{2D_+(j)D_-(j)}
 \ge\gamma(1-\sqrt r)^2(\gamma-\Gamma r)>0 .
$$
At the saturated absolute rate $\kappa=(b_{\rm pole}-b)/3$ this allows every $r<1$. The actual four expectations in (5) and the finite prefix at one common coupling remain open. The declared lower endpoint $-1/2592$ eventually lies below this running strip. On this strict strip the [separated-source upper bound][box] already implies that the absolute Ward denominator at $N/3$ decays faster than every inverse power of $N$.

## Sharpness of the one-clock contrast from transfer data

Take $(b_{\rm pole}-b)/3<\kappa<(b_{\rm pole}-b)/2$. Assign the two rates
$$
 w_d=3(b_{\rm pole}-b)-6\kappa,\qquad w_m=3\kappa
$$
to dominant and minority forward atoms, respectively, and exchange the rates for a second model. In each model the allowed temporal orientations are those of the [two-shell projected measure][band]. The models have identical four readings at $j=N/3-1$. They give opposite numerator signs for every fixed
$$
 \frac{3(b_{\rm pole}-b)-6\kappa}{3\kappa}<r<1 .
$$

Start both models with the same massless free forward projected matrices in physical clover units $g^2$, restricted to total transfer energy $E\ge\beta^{-1/2}$. Reflect the opposite-spin matrices on the reverse thermal arc. The omitted forward weight in divided-clover units is bounded by $C\beta^{-2}$: the photon energy is at least $c|k|$ and its squared clover residue times the bounded Wilson pole factor is at most $C|k|$ near zero three-momentum $k$. Its integral over $|k|\le C\beta^{-1/2}$ pays four powers of this radius. On the forward half of the torus the reverse contribution after truncation is at most $C g^2 e^{-N/(2\sqrt\beta)}$. The reference can also be chosen discrete at each cutoff. Move each retained matrix weight to the upper endpoint of its energy bin of width $N^{-2}$ before reflecting it. Through $N$ steps the Laplace-transform change in divided-clover units is at most $N^{-1}$ times the total trace mass by the mean value inequality. This preserves the $C_{b,K}\beta^{-1/8}$ comparison and the two fixed-shell lower bounds. The added matrix weights are diagonal in the electric–magnetic plane.

Put $S_N=N^{-2}e^{-\kappa N/\beta}$. Choose the forward contributions $F_d,F_m$ at $j$ by solving
$$
 F_d+e^{-w_m(N-2j)/\beta}F_m=S_N,\qquad
 F_m+e^{-w_d(N-2j)/\beta}F_d=rS_N.
$$
These are the actual opposite-spin arc factors since each unmixed clover switches its role under spin reflection. The coefficient matrix tends to the identity, so eventually $F_d,F_m>0$, $F_d/S_N\to1$ and $F_m/S_N\to r$. The four added readings at $j$ are independent of the rate assignment, and the common truncated free part there is $o(S_N/\beta^k)$ for every fixed $k>0$.

For either rate $w$ and $0\le u\le1/2$ the linear function
$$
              \kappa+w(u-1/3)-(b_{\rm pole}-b)u
$$
is nonnegative at both ends, hence throughout. The new forward and reverse readings at each integer $l$ are bounded by $C N^{-2}\exp[-(b_{\rm pole}-b)\min(l,N-l)/\beta]$, by using $u=l/N$ on the first half and reflecting on the second. In divided-clover units the perturbation to the short-clock bounds costs at most $C\beta N^{-2}$. The resulting positive matrix measures satisfy the absolute screened upper bounds, the two thermal orientations and the absolute rate floor in (5).

At $j,j+1,j+2$ the two new forward readings with rate $w$ have multiplier $e^{-hw/\beta}$ at shift $h$; the reverse and free errors are negligible even after multiplying by $\beta^2/S_N$. Substitution into the original independent-history products gives
$$
 \frac{-\beta^2P}{2S_N^2}\longrightarrow w_d^2-r^2w_m^2,\qquad
 \frac{\beta\widehat\delta}{2S_N^2}\longrightarrow(1+r)(w_d+rw_m)>0 .
$$
At the threshold $r=[3(b_{\rm pole}-b)-6\kappa]/(3\kappa)$ one can obtain both strict signs under the logarithmic floor in (5). In the construction of the atoms replace $\kappa$ by $\kappa+\beta^{-1/2}$ everywhere, holding $r$ fixed. This preserves (5) and the affine screening inequalities. In the first assignment $w_d-rw_m=-(6+3r)\beta^{-1/2}$. The centered multiplier $\beta(1-e^{-2w/\beta})/2$ differs from $w$ by $O(\beta^{-1})$ uniformly for these bounded rates. Since $w_d+rw_m$ stays positive, the first numerator is eventually positive. Exchanging the rates again gives a strictly negative numerator. Both models have the same full projected matrices at $j$, including their mixed entries. Convex interpolation of the two measures keeps both early matrices fixed. Its two original products vary continuously, and its denominator stays positive uniformly along the segment, since both full central norms equal $(1+r+o(1))S_N$ there and the sum of the two electric slopes has a strictly positive leading coefficient after negation. The segment therefore contains an exact zero of the numerator. A sign inference at or above the threshold requires further control of the interacting current matrix elements. [Exact odd- and even-period thermal sign replay](check_subpole_midpoint_current_rates.py)

Human operator Li Botao. OpenAI Codex derived the midpoint and four-reading estimates. Internal OpenAI Codex reviewers transfer_review and scope_review independently checked the all-period filter estimates and the physical-cut secants, respectively. The latter reviewer derived the fixed minority contrast estimate, checked the two rate assignments and supplied the threshold perturbation. The projected-shell symbolic check at `375d6163` and [the exact spatial filter, power and clock checks](check_full_spatial_ward_mass.py) passed.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[box]: all_period_subpole_conditional_boxes.md
[band]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_projected_spectrum.md
[sheet]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_ward_sheet.md
[curv]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md
[face]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md
[seam]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_gapped_comparison_seams.md
[electric]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_true_unfiltered_ward_time.md
[mag]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_signed_ward_magnetic_time.md
[narrow]: full_spatial_physical_clock.md
[cap]: physical_cap_diagonal_comparison.md
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md#original-two-spin-algebra

[quant]: full_spatial_ward_mass.md
[hodge]: quantitative_magnetic_ward_probe.md
[ref]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/rooted_plaquette_reflection.md
