# Independent review of balanced ribbons at the positive Wilson–Majorana endpoint

Issue 149, B08. Distinct AI review by OpenAI Codex for Li Botao. Fix a deterministic freely reduced walk of length $\ell$ on the lattice cover and a transverse translation by one $j$-link. Let $n$ count steps in directions different from $j$. Pair opposite occurrences of the same positive link on the cover, with $b$ pairs and $r=n-2b$ unmatched occurrences. For the original physical law $\nu$ at $m=1/2592$, set $a_k=\max_p\|P_p-1\|_{L^k(\nu)}$ over fundamental plaquettes $p$. The ribbon holonomy $H$ satisfies
$$
 \|H-1\|_{L^2(\nu)}
 \le r a_2+
 \left[\binom{n}{2}+b\bigl(1+\ell(\ell-1)\bigr)\right]a_4^2 .
$$
Here the fundamental normalized chord is the absolute value of the quaternion difference. [Directed ribbon construction](../../october/walk_ribbon_comparison_review.md)

**Pair cancellation.** The exact ribbon factorization puts later face occurrences to the left. A positive occurrence contributes the conjugate of $P$ by the lower prefix ending before its step. A negative occurrence contributes the conjugate of $P^{-1}$ by the lower prefix ending **after** its step, since the negative local face is $A^{-1}P^{-1}A$ for the positive lower link $A$. Longitudinal factors are one. For a pair the two prefixes end at the same lifted base. After cancelling their common initial segment, their relative transport $S$ is a closed subwalk or its inverse of length at most $\ell$. Sorting that subwalk by axis uses at most $\binom{\ell}{2}$ swaps, each costing the chord of one signed plaquette. Each remaining one-axis block has zero signed length and freely cancels. Minkowski's inequality gives $\|S-1\|_4\le\binom{\ell}{2}a_4$. Equality of the two bases only modulo the period can leave a winding path to which this filling does not apply.

After a common conjugation the two linear increments sum to $(P-1)+S(P^{-1}-1)S^{-1}$. The unit-quaternion identities are
$$
 P+P^{-1}-2=-|P-1|^2,\qquad
 |SXS^{-1}-X|=|(S-1)X-X(S-1)|\le2|S-1||X|.
$$
With $X=P^{-1}-1$, Hölder gives the stated pair cost. For the $n$ ordered unit factors, telescoping the product minus one minus its sum of linear increments costs at most the sum of the $\binom n2$ products of two increment norms. Each product costs at most $a_4^2$ in $L^2$, even on coincident projected plaquettes. No independence enters.

The physical exponential estimate (3) bounds $\sup_p\mathbb E_\nu\exp(\beta|P_p-1|^2/4)$ by $2^{3/2}\exp(C_m N^3e^{-N\log(1+m)})$. Since $e^x\ge x^2/2$ for $x\ge0$,
$$
 a_4^2\le
 \frac{\sqrt{32\cdot2^{3/2}\exp(C_mN^3e^{-N\log(1+m)})}}{\beta}.
$$
The balanced case has $r=0$. This uses the uniform one-face moment on the original positive-mass law, even when the filling crosses the periodic seam. [Physical one-face estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_quantitative_window.md#exponential-tails-of-the-divided-clovers)

**Sharpness from the moment hypothesis.** For $\beta\ge1$, let $I,J$ be anticommuting imaginary quaternion units. Put $A=\sqrt{1-1/\beta}+I/\sqrt\beta$ on the axis-1 link at $\mathrm{step}\,0$ and $B=\sqrt{1-1/\beta}+J/\sqrt\beta$ on the axis-2 link at $\mathrm{step}\,1$. All other links equal one. At zero take the commutator walk of the two squares in axes $(0,1)$ and $(1,2)$ with translation along axis 3. Its reduced length is 14, all lifted edges balance, and its upper transport is one. The lower holonomy satisfies
$$
 |ABA^{-1}B^{-1}-1|=|AB-BA|=2/\beta ,
 \qquad \max_p|P_p-1|\le4\sqrt{2/\beta}.
$$
I checked these products and the lifted edge counts at eight exact rational quaternion parameters. Repeating the field modulo four and averaging over a uniform period-four translation and vertex gauge transformations gives an invariant example for periods divisible by four. The displayed lower value occurs with probability at least $4^{-4}$, so its $L^2$ chord is at least $1/(8\beta)$. This proves the sharp power for the one-face moment implication. A lower bound of this order under the original Wilson–Majorana law remains open.
