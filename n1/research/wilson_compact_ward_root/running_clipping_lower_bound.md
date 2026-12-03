# A lower bound on the clipping cost at the logarithmic mass scale

Wilson–Majorana B08/C14. Li Botao with OpenAI Codex. Let $\beta=4\log N$, $3\mid N$, $V=N^4$, and fix any $A>0$. Set the singular-value threshold $d=A/\beta$ and take $-d\le m\le d/2$ within the bare cap. Let $Z_m>0$ be the original thermal partition and let $Z_{\rm clip}(d)$ integrate the product $H_d$ of the singular values clipped at $d$, counted once per Majorana pair. There is $C_A>0$ such that for all sufficiently large admitted $N$,
$$
 \log\frac{Z_{\rm clip}(d)}{Z_m}\ge
 V d^2\exp[-C_A\beta^{5/2}].                                          \tag{1}
$$
For sufficiently small fixed $A$, the direct upper bound on this logarithm is $e^{-c_A\beta^2}$. The lower bound requires no smallness condition on $A$. Its exponent uses the gauge action of a forced cube, including its interface with arbitrary exterior links. Pricing the largest possible one-link Wilson action separately on every internal bond would instead cost a constant times $\beta^3$.

## Cost of a cube conditional on its exterior

Use the [normalized charged spinor][cube] in a cube of side $L=\lceil K/\sqrt d\rceil$, with its fixed constant $K$ and margin $\eta>0$. Choose the fundamental lift about the single Cartan axis having eigenvalue arguments $\pm\arctan(\theta_\mu/2)$ on each internal forward link. Its operator distance from the identity is at most $|\theta_\mu|/2$. The parameter in direction $\mu$ depends only on its paired coordinate $n$. For $1\le n<L$ its absolute value equals $|2/n-2/(L-n)|$; it is zero at the endpoints under the cube prescription. Therefore
$$
 \sum_{\substack{1\le n<L\\\mathrm{coordinate\ sites}}}
    (2/n-2/(L-n))^2\le 16\sum_{\substack{n\ge1\\\mathrm{positive\ integers}}}n^{-2}.
$$
There are at most $(L+1)^3$ choices of the other coordinates per direction. Summing the squares of all prescribed fundamental distances gives at most $C L^3$.

Let the cube event require all its internal fundamental links to lie within operator distance $r=\eta d/16$ of these lifts. The sum of squared distances to identity on the event is at most $C(L^3+r^2 L^4)$. An entirely internal plaquette has Wilson deficit equal to half the squared fundamental operator distance of its holonomy from the identity. A four-factor telescope and Cauchy–Schwarz bound it by twice the sum of its four squared link distances. There are at most six incident plaquettes per link and at most $C L^3$ plaquettes touching an internal link and also an exterior link. The latter have deficit at most two for every exterior. Thus all action terms that vary in this conditional integral cost at most $C\beta(L^3+r^2 L^4)$ on the cube event; every such term is nonnegative throughout the denominator.

For the clipped law the [supporting polynomial][support] yields a one-link conditional *Haar* probability of a prescribed radius-$r$ ball at least $c r^{51}$ with the other links fixed and with density $H_d$. Iterate this inequality on the cube's internal links before restoring the Wilson weight. The Wilson action bound in the preceding paragraph, used only in the numerator, gives the following lower probability conditional on the complete exterior:
$$
 p\ =\ \exp\!\left[-C\{\beta L^3+\beta r^2L^4+
                               L^4(1+\log(1/r))\}\right].              \tag{2}
$$
The actual probability is at least $p$. The same argument holds for any fixed-degree absolute undivided Ward mark with constants depending on its one-link degree. It applies to either history with the other held fixed. No condition is imposed on the surrounding fundamental gauge field.

## Simultaneous disjoint singular directions

Pack the torus with $J\ge cV/L^4$ disjoint cubes separating their closed site supports, choosing them clear of the temporal seam. This follows by using grid spacing $L+2$ and discarding the last incomplete row on each axis for $N\ge4(L+2)$. Denote by $k$ the number of cube events that occur. The $k$ trial spinors are orthonormal and their images under $D_m$ have disjoint support, since the spinors vanish on their cube boundaries. Each image norm is at most $(1-\eta)d$. Min–max on their span gives at least $k$ individual singular values below or equal to $(1-\eta)d$, hence at least $k/2$ singular pairs. Fieldwise,
$$
 \frac{|p_m|}{H_d}\le (1-\eta)^{k/2},
$$
where $p_m$ is the oriented charge-normalized Pfaffian. Condition on each disjoint cube in turn. Other cube-event indicators are measurable in its exterior. Under the clipped probability, (2) bounds the conditional expectation of the factor contributed by that cube above by $1-p(1-\sqrt{1-\eta})$. Consequently
$$
 \frac{Z_m}{Z_{\rm clip}(d)}
 \le\frac{Z_{\rm abs}}{Z_{\rm clip}(d)}
 \le [1-p(1-\sqrt{1-\eta})]^J .
$$
Here $Z_{\rm abs}$ integrates the absolute original Pfaffian. Taking minus logarithms yields at least $Jp(1-\sqrt{1-\eta})$. With $L\le C_A\sqrt\beta$ and $r=\eta A/(16\beta)$ the three terms in the exponent (2) are bounded respectively by $C_A\beta^{5/2}$, $C_A\beta$ and $C_A\beta^2(1+\log\beta)$. This proves (1). For small fixed $A$ use the last assertion of [the direct normalization proof][support] for the upper bound.

For the two positive orientations of a nonzero full fixed-probe Ward mark, the same cube estimate implies that each orientation assigns the event $\sigma_{\min}(D_m)\le(1-\eta)d$ probability at least $e^{-C_A\beta^{5/2}}$. Use (2) on one cube under the absolute mark and apply the [center-invariant event comparison][sign] to the singular-value event, which contains that cube event. The conditional cube estimate concerns assigned fundamental lifts; only the resulting singular-value event is center invariant. These lower bounds also hold at fixed $A\ge77/100$. They supply no strict inequality between the two integrated current orientations there.

[cube]: localized_clipped_excess.md
[support]: clipped_slice_normalization.md
[sign]: current_singular_tail.md
