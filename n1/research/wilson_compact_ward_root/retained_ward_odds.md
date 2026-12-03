# The two current orientations on the entire bare mass interval

Li Botao with OpenAI Codex. Wilson–Majorana B08.3.3 at $\beta=4\log N$, $3\mid N$, $N\ge36$, $|m|\le1/2592$. Take the full fixed-origin clover probe in each independent history, with the physical antiperiodic seam and the centered sink at $t=N/3$. Let $F$ denote the real undivided two-history integrand of the physical Ward numerator, or any nonzero real contrast of that numerator with the Ward denominator. Let $M_+$ and $M_-$ denote the integrals of $\max(F,0)$ and $\max(-F,0)$ in product Haar with the two original Wilson action factors. The positive common partition normalization cancels from their odds. Translation invariance makes the integrated signed reading equal to the reading with independently averaged origins.

Use the mass-independent product of [spatial cutoffs][spatial] with $d=N^{-2/3}$, and write $M_{\pm,\Phi}$ for the same orientation masses with one such factor in each history, in the same raw units. Uniformly throughout the **whole** original mass cap, for a constant $c>0$ and sufficiently large admitted $N$,
$$
 0\le 1-\frac{M_{\pm,\Phi}}{M_\pm}\le e^{-cN\log N},\qquad
 \left|\log\frac{M_{+,\Phi}}{M_{-,\Phi}}-
           \log\frac{M_+}{M_-}\right|\le 2e^{-cN\log N}.              \tag{1}
$$
This includes the fixed lower endpoint as $N$ grows and masses $m=-A/\beta$ inside the cap for any fixed $A>0$.

Indeed the [exact finite center transformations at the probe][center] give
$$
 \frac{M_++M_-}{\min(M_+,M_-)}
 \le 1+\cosh(28\beta+\log 6)=1+3N^{112}+N^{-112}/12 .
$$
A nonzero mark therefore has both orientation masses strictly positive. On the probability proportional to $|F|$, the spatial lower-tail estimate applies to either history after freezing the other, since the individual link degree is bounded independently of $m$ and of the contrast coefficients. If $q_3$ denotes its bound for one slice at $3d$, multiplication by the two cutoffs removes at most $2Nq_3(M_++M_-)$ from their sum. Each individual loss is nonnegative. Consequently both retained fractions belong to $[1-\epsilon,1]$ with
$$
 \epsilon=2Nq_3(1+3N^{112}+N^{-112}/12).
$$
This gives the first inequality and bounds the absolute log-odds error by $-\log(1-\epsilon)\le2\epsilon$ once $\epsilon\le1/2$. This proof uses no clipped-to-signed vacuum ratio at the tested mass. For a fixed finite list of word degrees one may instead choose $d=b/\beta$ with $b>0$ sufficiently small for the spatial tail; both errors are then bounded by $e^{-c_b\beta^{3/2}}$ with adjusted constants.

Both signs thus survive the restriction, also in the smaller window where the underlying restricted gauge law is a positive probability and the retained Wilson matrix has a uniform inverse floor at each cutoff. Outside that window the same odds bound holds for the two positive parts of the original signed kernel. To certify a negative lower endpoint it suffices to bound the retained log odds above by a number strictly below $\log(1-\epsilon)$. The sign of these retained log odds is undetermined.

[spatial]: positive_slice_ward.md
[center]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/fixed_probe_ward_center_signs.md
