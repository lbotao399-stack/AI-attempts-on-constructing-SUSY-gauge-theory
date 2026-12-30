# A positive height measure for a signed neighbouring pair

[Theorems](SeaFilter/Result.lean) · [Height identity](SeaFilter/Coefficient.lean) · [Sign recovery](SeaFilter/Exact.lean) · [Verification](REPLAY.md)

This is a finite-stage result for the adjoint overlap construction, [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the mathematical argument, Lean proofs and checks. The direct input is the [prescribed-neighbour package](../overlap_d01_sea_translations_20261231/README.md) of [#2066](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2066) at `d3c36df180fbebfeabc5b6450fe333937fe8ff8a`, adopted unchanged in [#2110](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2110). The base on main is `6a3192d3c0f21cbfc5a3fc0127e2a31aae55dcc5`.

## What does the height tell us?

Consider a single [original stage](../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean) with $n\ge2$ sites per axis, the four antiperiodic seams, the original collar, $\rho>0$ and $0<m=a_{\rm lat}\rho\le1$. A **height** $c$ is a singular value of the massless overlap matrix $D$. Keep the full projection $E_c$ of $D^*D$ at $c^2$. All repeated values have one combined projection.

Prescribe any site $x$, axis $\mu$, Weyl row $l$ and colours $a,b$. Use $y=x+\hat\mu$ and the unique nonzero column $j$ of row $l$ of $\gamma_\mu$. Write $\lambda$ for that unit entry times the seam sign. Use the ordered bare coordinates $e_{yjb}$ and $C\overline{e_{xla}}$ with the original overlap dressing. Let $V(\phi)$ be their signed two-field reading with a bounded measurable disk test of the fundamental link $u=U_{x\mu}$ and the height. Let $M(v)$ use the transported first row $\sum_b R_{ab}(u)e_{yjb}$ and a test of the height, where $R$ is the real adjoint representation.

There is a single positive finite Borel measure $\nu_s$ on the heights, common to **all** these indices. Its mass is the previously measured $A_s>0$. With normalized Haar measure $du$ and $r=R_{ab}$, the two [exact readings](SeaFilter/Result.lean) are

$$
-\lambda M(v)=\int v(c)\,d\nu_s(c),\qquad
-\lambda V(\phi)=\int r(u)\phi(u,c)\,du\,d\nu_s(c).
$$

The product describes this signed observable. It makes no assertion of independence between a spectral height and other variables of the original gauge history. The coefficient already includes all the field integrations except the displayed Haar and height variables.

| Information available to the test | Largest modulus among complex disk tests |
| --- | ---: |
| Bare pair, height alone | $0$ |
| Bare pair, just the sign of $r$ | $A_s/2$ |
| Bare pair, the entire link and the entire height | $A_s/2$ |
| Transported pair, any measurable binning of height, including the constant bin | $A_s$ |

The [same ceiling](SeaFilter/Sign.lean) holds for every record between the sign and the full joint readout. The [matched optimum](SeaFilter/Height.lean) is attained by the constant one. A nonnegative test in $[0,1]$ on the bare pair has half the corresponding disk optimum, even when the joint record is compressed arbitrarily. A zero-one event attains it.

## Where the signal lies

Put $N=12n^4$, $d_2=4/25$ and $d_n=1/4$ for $n\ge3$. On every field of nonzero gauge density, let $H=\chi X$ be the Hermitian Wilson matrix, $J=V_0-V_0^*$ with $V_0=\chi\,\mathrm{sgn}(H)=2D-I$, and $K=(mI+(1-m)D)^{-1}(I-D)$. Define
$$
b(c)=4c^2(1-c^2),\quad p_m(c)=m^2+(1-m^2)c^2,\quad
h_c=\operatorname{Re}\operatorname{Tr}(|H|E_c).
$$
The [coefficient identity](SeaFilter/Coefficient.lean) and [trace bounds](SeaFilter/Sandwich.lean) give
$$
s_m(c)=\operatorname{Re}\operatorname{Tr}((X-X^*)K E_c)
=\frac{b(c)h_c}{p_m(c)},\qquad
\frac12\operatorname{rank}E_c\le h_c\le\frac{57}8\operatorname{rank}E_c .
$$
Indeed $-J^2 E_c=4b(c)E_c$ by the [overlap circle](SeaFilter/Circle.lean). With $B=K E_c$ the massive inverse identity is $2p_m(c)(B^*-B)=J E_c$. Pair the two sides with $X-X^*$ using the real Hilbert-Schmidt inner product. The left side gives $4p_m(c)s_m(c)$. For the right side, $X=V_0|H|$ and cyclicity move the commuting $J E_c$ across $V_0$. This gives $-\operatorname{Re}\operatorname{Tr}(|H|J^2 E_c)=4b(c)h_c$. The argument does not require $E_c$ to commute with $|H|$.

At each supported field the coefficients are nonnegative, vanish at $0,1$ and are bounded by $57\operatorname{rank}(E_c)/2$. The sign here concerns the trace over the full set of slots and directions. Positivity of a single diagonal at a fixed field is unnecessary.

With $w_s(U)$ the gauge density times the real part of the oriented sea Pfaffian and $Z_s=\int w_s(U)\,dU$, the [measure](SeaFilter/Measure.lean) is
$$
\nu_s(W)=\frac1{8N Z_s}\int w_s(U)\sum_{c\in W}s_m(c)\,dU .
$$
Use zero integrand where the sea weight vanishes. The [intertwining proof](SeaFilter/Move.lean) adapts the [two spectral resolutions for gauge frames](../overlap_d01_record_rotations_20261230/SeaFrames/Filter.lean) to the lattice basis changes. The [reflected block identity](SeaFilter/Reflected.lean) extends the [unfiltered trace proof](../overlap_d01_neighbour_response_20261230/SeaHopping/Forward.lean) using commutation with the height projection. The proof obtains [Borel measurability](SeaFilter/Atomic.lean) from the signed rows, without choosing a global measurable eigenbasis. Site translations, transverse reflections, root colour cycles and axis swaps give a [common integrated diagonal](SeaFilter/Axis.lean) for each bounded Borel height test. The [longitudinal reflection](SeaFilter/Flip.lean) conjugates the trace and the test together. There are four axes and two orientations. Their sum gives [exactly the factor $8N$](SeaFilter/Average.lean) before the vacuum division. This proves the matched formula by [kernel integration](SeaFilter/Kernel.lean). The previous [open-path identity](../overlap_d01_neighbour_response_20261230/SeaHopping/Projection.lean) then gives the bare formula by [Fubini](SeaFilter/Pair.lean).

For any Borel window $W$ with $b(c)\le t$ outside it in $[0,1]$ and $0\le t<1$, the [deterministic count](SeaFilter/Fraction.lean) and [integrated lower bound](SeaFilter/Retained.lean) are
$$
\frac1N\sum_{c\in W}\operatorname{rank} E_c\ge
\frac{8d_n/57-t}{1-t},\qquad
\nu_s(W)\ge\frac{d_n-57t/8}{8}.
$$
Use the [mass-one comparison](SeaFilter/Distribution.lean) at the **same gauge field** to get $\sum_c b(c)h_c\ge Nd_n$. No change of sea measure occurs. Bound the discarded summands by $57t/8$ per slot and the retained ones by $57/8$ per slot. On the retained part $p_m(c)\le1$.

In the [fixed window](SeaFilter/Interior.lean) $1/400<c^2<399/400$ take $t=1/100$. Counting [with multiplicities](SeaFilter/Multiplicity.lean) gives the following values.

| Side | Minimum fraction of all slots | Minimum height mass | Minimum bare modulus with sign restricted to the window |
| --- | ---: | ---: | ---: |
| $n=2$ | $1/80$ | $71/6400$ | $71/12800$ |
| $n\ge3$ | $1/40$ | $143/6400$ | $143/12800$ |

The mass has [no endpoint atoms](SeaFilter/Marginal.lean). These bounds do not exclude accumulation near zero along a sequence of cutoffs.

## Exact loss on a compressed record

Fix any sub-$\sigma$-algebra of the Borel observations of $(u,c)$ and pull it back by the original link-height map. Define the positive measure and sign
$$
d\mu_{ab}=|r(u)|\,du\,d\nu_s(c),\qquad \sigma(u,c)=2\mathbf1_{\{r(u)\ge0\}}-1.
$$
The mass is $A_s/2$ by the [Haar moment](../overlap_d01_open_endpoint_20261230/SeaEndpoint/Half.lean), and $\int\sigma\,d\mu_{ab}=0$. For the chosen record let $P$ denote the optimal bare disk modulus. Then
$$
P=\frac{A_s}{2}-2\min_q \mu_{ab}\{q\ne\sigma\},
$$
where $q$ ranges over measurable binary predictions with values $\pm1$ on that record. These are **masses**. Dividing by $A_s/2$ converts them into probabilities.

The [reduction to the measured product](SeaFilter/Records.lean) uses bounded factorization in both directions. The sign of the conditional mean achieves the disk optimum and is again binary. Each [binary prediction](SeaFilter/Mistakes.lean) contributes $+1$ on a match and $-1$ on an error. Thus [equality](SeaFilter/Exact.lean) requires and suffices for sign recovery almost everywhere under $\mu_{ab}$. On a finite record the [answer](SeaFilter/Labels.lean) is the sum over cells of the absolute differences of the two sign masses. For nonnegative tests, centering and doubling give the upper bound $P/2$. The positive half of a maximizing sign gives an [attaining event](SeaFilter/Positive.lean).

An attempt to take a modulus separately on each gauge field would estimate a different observable. The conditional mean in the prediction rule is taken after projection to the measured record. A test can use the spectral height but does not see an eigenvector, an individual vector inside a multiple height or the remaining links.

The result concerns one adjacent pair at positive sea mass. The sites are one lattice step apart. It supplies neither a lower bound at fixed positive physical separation nor an interacting zero-mass limit, a multi-insertion bound or a mass gap. No score changes are proposed.
