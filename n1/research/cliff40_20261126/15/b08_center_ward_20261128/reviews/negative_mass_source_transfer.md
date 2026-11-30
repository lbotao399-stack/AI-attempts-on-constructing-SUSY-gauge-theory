# Negative running mass, the sampled second inverse, and signed source normalization

Independent review by OpenAI Codex, issue 149, 30 November 2026. Set $m=-12/(25\beta)$ with $\beta/\log N$ tending to a finite positive number. Use the original thermal spin structure and its conditional signed bare partition $Z_m>0$. All temporal links and the spatial links of finitely many specified slices may be fixed as in the bare forest theorem. Let $G$ be its no-bad-box event and $h'=c/\beta>0$ its accretivity margin. If $F_j$ is the full comass of the undivided original fine $2j$-row complementary Pfaffian, including $F_0=|\operatorname{Pf}(C_fD_W)/\operatorname{Pf}(C_f)|$, the theorem gives, for the unnormalized conditional Wilson measure $d\nu$,
$$
 Z_m^{-1}\int F_j\,d\nu\le C(h')^{-j},\qquad
 Z_m^{-1}\int_{G^c}F_j\,d\nu\le C(h')^{-j}e^{-c'\beta^2}.
 \tag{1}
$$
The constant is uniform in the fixed source pins and $j$. This is a comparison to the signed **bare** partition. [Conditional forest, equation (2)](conditional_angular_forest.md)

## Two ratio-three steps with the terminal fermion integrated

For two compatible ratio-three steps and the small admissible October cutoffs, prescribe $p>0$. At logarithmic outgoing stiffness the original outgoing gauge transition at every fine $U$ gives the measurable event $H=\{\operatorname{Re}L_2\ge gI\}$ probability at least $1-N^{-p}$ for some $g>0$. This covers the stated mass eventually. On $G$, $\operatorname{Re}D_W\ge h'I$ and the first Schur square also gives $\operatorname{Re}L_2\ge3h'I/(1+h')$ for every outgoing field. Indeed $\|Q_1\|\le1$ and minimizing $h'\|x\|^2+\|Q_1x-\sqrt3 y\|^2$ costs at least $3h'\|y\|^2/(1+h')$. Thus $L_2$ is invertible on $G\cup H$. [Fixed-input sampled gap](sampled_superbox_gap.md) · [Two-step matrices][matrices]

Let $Y$ be the raw coefficient tested on any $2k$ unit rows on the direct sum of the fine, intermediate and terminal fermions, after integrating all three. Rows may depend measurably on the gauge history. A fixed bounded gauge factor of modulus at most one is also allowed. Write the two normalized kernel integrations at fixed fine fermion $\lambda$ as
$$
 \chi_1=Q_1\lambda/\sqrt3+\xi_1,\qquad
 \chi_2=Q_2Q_1\lambda/3+Q_2\xi_1/\sqrt3+\xi_2 .
$$
The independent Berezin innovations $\xi_1,\xi_2$ have charge-stripped contact $I/3$. The map from $\lambda$ to the three mean fields has squared norm at most $13/9$. The contact on their direct sum has norm at most $b=(1+1/\sqrt3)^2/3$. Select $2j$ rows to pull back to the fine layer and pair the rest using these contacts. With $(-1)!!=1$ this gives, on **every** gauge history,
$$
 |Y|\le
 \sum_{\substack{0\le j\le k\\{\rm fine\ source\ pairs}}}
 \binom{2k}{2j}(2k-2j-1)!!\, b^{k-j}(13/9)^j F_j(U).
 \tag{2}
$$
The right side is independent of the outgoing history. It includes the full charge and all spin components through the original fine comass, including at singular matrices. [Normalized composed kernel, equations (5)–(9)][composition]

Integrate (2) with the original normalized outgoing transition. Equations (1) and (2) bound the absolute contributions in signed $Z_m$ units by the following quantities, with $C_k$ independent of $N$:
$$
\begin{array}{c|c}
 G^c&C_k\beta^k e^{-c'\beta^2}\\
 H^c&C_k\beta^k N^{-p}\\
 G^c\cap H^c&C_k\beta^k e^{-c'\beta^2}N^{-p}
\end{array}
\tag{3}
$$
The third line follows by conditioning on $U$ before applying (1). It does not require independence of the two bad events. One can evaluate the very same physical coefficient by the sequential $L_1,L_2$ Schur formulas on $G\cup H$ and the polynomial innovation expansion on $G^c\cap H^c$. The latter has the last bound in (3). The terminal Berezin integral in this evaluation remains a polynomial operation at all terminal masses. For any fixed $r>0$, inserting $\|L_2^{-1}\|^r$ only on $G\cup H$ costs at most $C_{k,r}\beta^k$ in the same signed units. The cost on $H$ is $g^{-r}$ times (2), while on $G\cap H^c$ the inverse costs at most $[(1+h')/(3h')]^r$ and the outgoing exception has probability $N^{-p}$. These estimates leave the untruncated reciprocal moment on $G^c\cap H^c$ open. [Outgoing inverse estimates](two_endpoint_inverse_moments.md)

There is also an exact evaluation with a different auxiliary outgoing sampling rule. Keep the original outgoing law on $G$. For $U\in G^c$, condition that law on $H$ and divide by its conditional probability. For any coefficient (2), the change of its signed-normalized integral is at most twice the third bound of (3), by the total variation at each such $U$. For row tests and gauge marks depending only on the fine data, with insertions on the fine and intermediate layers alone, the change is **exactly zero**. Integration of the unmarked $\chi_2$ and of the terminal gauge transition is one, leaving $Y$ independent of the first outgoing field. This includes the six original physical Ward rows and preserves their separate-history products. Their signs still require evaluating those rows. A bounded gauge observation depending on the first outgoing field uses the quantitative bound in (3).

## Sampling with the terminal fermion set to zero

At two steps let $a$ be the first factor, $\ell$ the second and $L=a\ell$. Hold the final fermion at zero. At a fixed gauge history the intermediate diagonal block before eliminating the fine field is $B=aI+Q_2^\dagger Q_2$. Integrating the intermediate field first gives contact $B^{-1}C_1^{-1}$ and mean $\sqrt a\,B^{-1}Q_1\lambda$. Their respective norm bounds are $a^{-1}$ and $a^{-1/2}$. The remaining fine precision and terminal contact are
$$
 A=D_W+L^{-1}Q_L^\dagger c_L^{-1}Q_L,\qquad
 Q_L=Q_2Q_1,\qquad
 c_L=\ell^{-1}(I+a^{-1}Q_2Q_2^\dagger).
$$
Indeed $I-aB^{-1}=Q_2^\dagger(aI+Q_2Q_2^\dagger)^{-1}Q_2$. The two-step vacuum with both fermion layers integrated at this clamp is $\det(c_L)^{1/2}\operatorname{Pf}(C_fA)/\operatorname{Pf}(C_f)$, with the original scalar from both kernels. Integrating the fine field first instead gives the successive Pfaffians of $L_1,L_2$ and the original scalar kernel factors. A finite intermediate insertion replaces the second Pfaffian by its corresponding complementary polynomials. These identities agree on the entire compact field space by polynomiality. [Clamped finite-source theorem][clamped] · [Intermediate sources under that clamp][retained]

For a funded two-step prefix, (1) has a clamped analogue with the **clamped signed** $Z_{\rm cl}$, the comass of $A$, and the same $\det(c_L)^{1/2}$ in every integral. In particular, at $-12/(25\beta)$ the contribution of bad fine boxes to $2k$ unit intermediate-source rows costs at most $C_k a^{-k}(1+(h')^{-1})^k e^{-c'\beta^2}$ in these units. Apply (2)'s pairing argument with contact bound $1/a$ and fine mean squared norm $1/a$. Finite tests mixing fine and intermediate rows have squared mean bound $1+1/a$. The result controls alternating minors. A single Pfaffian cancels one skew pair at a zero; repeated powers of the same reciprocal singular value can grow, as the two skew blocks $\eta C_2,C_2$ with unit standard two-dimensional charges show: the vacuum has modulus $\eta$ and the inverse norm equals $1/\eta$ for $0<\eta<1$. The pinned clamped forest pays a deletion cost per box volume bounded by a constant times $\log(2+L)/L^4$ plus a vanishing boundary term, and uses divergence of the first funded factor. At fixed $a=\ell=3$, $L=9$, this argument gives no vanishing bulk cost. [Flat-entropy mass window][flat] · [Funded deletion and exceptional comass][forced] · [Quadratic terminal calculation](funded_terminal_precision.md)

## Comparing the two scalar normalizations at fixed terminal dimension

For a general compatible prefix let $L$ be its total factor, $\ell$ its last factor and $n$ its number of terminal charge pairs, equal to six times the terminal site count. The composed normalized kernel gives $\ell^{-1}I\le c_L\le3I/(2\ell)$ and a fine penalty $L^{-1}Q_L^\dagger c_L^{-1}Q_L$. In a unit charge-pair basis insert this penalty as a product of $n$ elementary bilinears. Each pulled-back pair costs at most $\ell/L$ in the fine comass. With $\langle\cdot\rangle_{\rm bare}$ denoting the signed bare vacuum average over the same normalized gauge history, (1) gives
$$
 \left|\frac{Z_{\rm cl}}{Z_m}
       -\left\langle\det(c_L)^{1/2}\right\rangle_{\rm bare}\right|
 \le C\left(\frac{3}{2\ell}\right)^n
       \left[\left(1+\frac{\ell}{Lh'}\right)^n-1\right].
 \tag{4}
$$
This expansion takes the complete terminal top degree. The factor $\binom nj$ counts the distinct $j$ pairs and (1) bounds their $2j$ fine-source coefficient before signed normalization.

Let $\eta$ denote the negative part of the original fine vacuum integrated in units of $Z_m$. Its support lies in $G^c$, so $\eta\le C e^{-c'\beta^2}$. Since $\ell^{-n}\le\det(c_L)^{1/2}\le(3/(2\ell))^n$, the contact mean is at least
$$
 \ell^{-n}\,[1-((3/2)^n-1)\eta].
$$
For fixed terminal side and fixed $\ell$, $L=N/N_{\rm out}$; the right side of (4) is bounded by $C_{n,\ell}\beta/N$. In particular $Z_{\rm cl}/Z_m\ge\ell^{-n}/2$ eventually. With $2k$ additional unit fine rows, keeping the degree-zero term too and using the exceptional estimate in (1), the absolute bad-fine contribution in bare $Z_m$ units is at most
$$
 C(h')^{-k} e^{-c'\beta^2}
 \left(\frac{3}{2\ell}\right)^n
 \left(1+\frac{\ell}{Lh'}\right)^n .
$$
This gives a scalar comparison in either signed normalization at fixed terminal dimension. For two fixed ratio-three steps, $n=6(N/9)^4$ and $L=9$; (4) then leaves the retained scalar uncontrolled uniformly in $N$. The estimate for fully integrated fixed physical sources in (3) uses the original signed normalization at this very ratio.

[matrices]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L39-L85
[composition]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md#L57-L119
[clamped]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_october_clamped_sources.md
[retained]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/october_retained_history_sources.md
[flat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/flat_plaquette_forest_mass.md
[forced]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_forced_sources_review.md
