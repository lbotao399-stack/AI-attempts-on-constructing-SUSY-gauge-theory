# The neighbouring pair at exactly zero sea mass

[Lean entry](SeaZero/Result.lean) · [Moving records](SeaZero/Uniform.lean) · [One bit](SeaZero/Optimal.lean) · [Replay](REPLAY.md)

Fix the original four-antiperiodic regulator with $n\ge2$ sites per direction and its original gauge density. At **zero** sea mass, one Borel measure $\nu_0$ on the singular heights gives the entire signed response of every prescribed adjacent pair below. It has positive mass in a fixed interior band. A single sign of the observed fundamental link achieves the same optimum as the entire link and the exact height. Height alone loses the whole bare response.

This is a finite-regulator extension of [the positive-mass law](../overlap_d01_spectral_response_20261231/README.md). The passage to zero uses the **undivided ordered word** even on configurations with zero modes. The determinant is never inverted there.

## Readings at the original denominator

Let $N=12n^4$, $y=x+\hat\mu$ and $u=U_{x\mu}$. Fix any Weyl row $l$ and colours $a,b$. Write $j$ for the nonzero column of row $l$ in $\gamma_\mu$ and $\lambda$ for the entry including its antiperiodic seam sign. Write $R_{ab}$ for the real adjoint entry and $du$ for probability Haar on $\mathrm{SU}(2)$.

Use the ordered two-source word with first row $e_{yjb}$ and second row $C\overline{e_{xla}}$, retaining the original overlap dressing. Apply the whole massless height projection $E_c$ to the first row at each distinct singular value $c$ of $D$. Sum those terms against a measurable disk test $\phi(u,c)$ before integrating the links. Divide once by the real part of the [original massless vacuum](../mass_gap_u02_original_denominator_20261228/ActualU2OriginalDenominator.lean). Call the answer $V_0(\phi)$. Let $M_0(v)$ replace the first row with $\sum_b R_{ab}(u)e_{yjb}$ and use a height test $v(c)$. Then [the two identities](SeaZero/Result.lean) are

$$
-\lambda M_0(v)=\int v(c)\,d\nu_0(c),\qquad
-\lambda V_0(\phi)=\int R_{ab}(u)\phi(u,c)\,du\,d\nu_0(c).
$$

The second formula uses [the measure](SeaZero/Product.lean) $d\mu_0=|R_{ab}(u)|\,du\,d\nu_0(c)$ and the multiplier $\sigma=\operatorname{sgn}R_{ab}$ with value $1$ at zero. This product description concerns the signed measurement. It implies no independence for other functions of the links.

The measure is concentrated in $0<c<1$. Write $A_0=\nu_0(\mathbb R)$ and $W=\{c:1/400<c^2<399/400\}$. The [inherited lower bounds](SeaZero/Heights.lean) are uniform in the displayed regulator indices.

| Lattice | $A_0$ at least | $\nu_0(W)$ at least | Bare sign readout restricted to $W$, modulus at least |
| --- | ---: | ---: | ---: |
| $n=2$ | $1/50$ | $71/6400$ | $71/12800$ |
| $n\ge3$ | $1/32$ | $143/6400$ | $143/12800$ |

The [window identity](SeaZero/Channel.lean) actually gives $|V_0(\sigma 1_E)|=\nu_0(E)/2$ for **every** Borel height set $E$. The signed reading against $\sigma v$ equals $M_0(v)/2$ for every disk test $v$.

## The measurement available to a reader

Let $\mathcal G$ be any sub-$\sigma$-algebra of the joint Borel record of $(u,c)$. Define $P_0(\mathcal G)$ as the greatest bare modulus using a $\mathcal G$-measurable complex disk test. The maximization is over the pullback to the actual history. The real interval $[0,1]$ gives exactly $P_0(\mathcal G)/2$, [attained by an event](SeaZero/Decision.lean).

For a $\mathcal G$-measurable guess $q$ taking values in $\{-1,1\}$ let $L_0(q)=\mu_0\{q\ne\sigma\}$. The least error is attained, with

$$
P_0(\mathcal G)=A_0/2-2\min_q L_0(q).
$$

Indeed $\int q\sigma\,d\mu_0=A_0/2-2L_0(q)$, and the phase of the conditional mean provides a binary maximizer. Thus [full recovery](SeaZero/Optimal.lean) is equivalent to having a measurable version of the sign, up to $\mu_0$-null sets.

| Information | Bare disk optimum | Transported disk optimum |
| --- | ---: | ---: |
| Any measurable binning of height | $0$ | $A_0$ |
| Sign alone or any finer joint record | $A_0/2$ | — |

For the [transported result](SeaZero/Blind.lean) the constant test $1$ already suffices. The dash marks a case outside that optimization statement.

## Why zero modes are allowed

1. [Polynomial degree](SeaZero/Word.lean). At fixed links, a mass-independent ordered $k$-row insertion has degree at most $\lfloor(N-k)/2\rfloor$ in the dimensionless mass $m$ for $k\le N$. Each remaining pair contributes an affine Majorana entry. Inadmissible lengths give the zero word. For two rows the degree is at most $d=(N-2)/2$. Projecting to $E_c$ and applying a bounded joint test preserve this bound because the massless projection and the test in this identity are fixed as $m$ varies.
2. [Integration](SeaZero/Basis.lean). For the general two-row assertion require both families to be measurable and bounded on the gauge support. In Lean the hypothesis uses `Controlled (stage r 0)`, whose dimensionless mass is **one**. It tests the support even when the zero-mass Pfaffian vanishes. At the $d+1$ positive nodes $m_i=1/(i+1)$, integrability follows from the existing positive-mass estimates. The [finite interpolation sum](SeaZero/Transfer.lean) gives integrability and the exact gauged integral at every real $m$. The vacuum uses its own degree $N/2$.
3. [Division](SeaZero/Vacuum.lean). Write $Z(m)$ for the real part of the integrated vacuum with the same regulator. The original flat-configuration and orientation proof gives $Z(0)>0$. Let $\ell_i$ denote the Lagrange polynomials at the positive nodes. The normalized reading $F_m$ for a fixed pair and the same test satisfies, whenever $Z(m)\ne0$,
   $$
   F_m=\sum_{i=0}^d w_i(m) F_{m_i},\qquad
   w_i(m)=\ell_i(m)\frac{Z(m_i)}{Z(m)}.
   $$
   These coefficients can be negative. Dividing before interpolation without the vacuum ratios would give a different quantity.
4. [Positive measure](SeaZero/Prices.lean). The signed combination $\sum_i w_i(0)\nu_{m_i}$ integrates each bounded height test to the phase-corrected zero-mass reading. For every Borel event its value is the limit of nonnegative values at $1/(j+1)$ as $j\to\infty$. Consequently the positive part of the finite **list of coefficients** gives a measure dominating the negative part. [Subtracting the latter](SeaZero/Recombine.lean) produces a positive finite measure. The construction uses a fixed reference label. The limit identity for the transported row proves that this one measure works for every label.
5. [Changing the test](SeaZero/Limits.lean). The exact difference $w_i(m)-w_i(0)=m\,s_i(m)$ has a coefficient continuous at zero by [polynomial division](SeaZero/Coordinate.lean). With $T_i$ the integrated absolute row cost `readTV` at node $i$, every measurable test of modulus at most $M$ obeys
   $$
   |F_m-F_0|\le |m|\sum_i |s_i(m)|\,M T_i .
   $$
   The comparison uses the same test on the two sides of each difference. Now the test may depend on $m$.

## Stability of decisions

For a fixed regulator and colour pair there are $K>0$ and a neighbourhood of zero such that, for every $0<m\le1$ in it, [the same bound](SeaZero/Uniform.lean) holds for every record $\mathcal G$ and every measurable binary $q$ in that record. Write $D_m(q)=L_m(q)-\min_{p}L_m(p)$, minimizing over that record at mass $m$. Then

$$
|P_m(\mathcal G)-P_0(\mathcal G)|\le Km,\qquad
|D_m(q)-D_0(q)|\le Km .
$$

The second estimate follows by subtracting twice the excess from the optimum to obtain the signed reading. The total masses cancel. In particular, a positive-mass optimum used at zero loses at most $Km$ in error mass. The record and the rule may both change with $m$. Neither needs to converge.

The constant in this interpolation estimate may depend on the cutoff. The insertion sites are a single lattice step apart. The result leaves open uniform estimates for changing physical rows at fixed positive separation as the spacing vanishes, higher insertions and the joint limit of the full interacting family. It makes no change to the accepted positive-sea trajectory or to the scores.

## Provenance

Adjoint overlap [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). The main input is `7f5c603a17006311206a35c84be256d9b6b93ab2`, including [#2117](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2117) at `81bb79a093e5085ccfad03f83ce32cc8d560894a` through [#2122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2122). Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for mathematics, Lean and verification.
