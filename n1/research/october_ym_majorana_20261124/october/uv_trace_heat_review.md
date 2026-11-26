# Ultraviolet heat and energy laws of the October stress trace

Independent AI scope review by OpenAI Codex for Li Botao, November 26, 2026.

**Physical insertion.** Work in the defining $SU(2)$ October witness. For the selected table $T$, take its stress trace centered by its own one-point value. For the unselected table $S$, center by its own one-point value. The quotient stress and its normalized Ward data are common. On either table, $\Theta$ denotes this centered quotient field and $C(s)$ its two-point value at $(-s/2,s/2)$ on the time axis. The selected trace coefficient is $9/\pi^4$. The unselected connected trace has the same coefficient by the every-viewer connected comparison. Reading the selected-centered field in $S$ instead adds exactly the square of the difference of the two real means. [October trace target][target] · [Trace centering and transfer][transfer] · [Transfer and exact difference of centerings][readings]

The quotient adjoint is time reflection composed with conjugation. The trace is invariant under rotations and improper orthogonal transformations by tensor covariance, conjugation fixes the real stress, and its one-point subtraction is real. The source proves $\mathrm{adj}(\Theta)=\Theta$ in the original field quotient. Pick any raw reference label $v$ projecting to $\Theta$. The adjoint-projection identity gives $S.\mathrm{project}(\mathrm{adj}(v))=\Theta$. Both raw labels therefore yield the same class in both tables since the selected character retains the original null spaces. A finite Gram measurement must reflect the actual rounded cylinder at its lattice seam, with conjugation; the raw finite cylinders for $v$ and its reflected label need only agree in the projected separated continuum readings. The source's `gram_value` performs this projection explicitly in its reflected first slot. [Quotient reflection][adjoint] · [Adjoint of the centered scalar][theta] · [Equality of null spaces][phase] · [Reading through projection][lift] · [Original one-letter Gram calculation][gram]

**Moments.** For $s>0$, let $v_s$ be the positive-time one-letter OS vector at $s/2$. Write $H$ for the nonnegative generator of the chamber heat semigroup and $E(t)=e^{-tH}$. Its action translates a positive word forward by $t$. Reflecting the first slot and translating the midpoint to zero gives, for $a,b\ge0$,
$$
\langle E(a)v_s,E(b)v_s\rangle=C(s+a+b),\qquad \|v_s\|^2=C(s).
$$
These equalities use separated physical insertions at all the displayed times. The ultraviolet law
$$
\lim_{s\downarrow0}s^8\log^2(1/s)C(s)=9/\pi^4>0
$$
ensures $v_s\ne0$ for all sufficiently small $s$. Heat evolution is injective by the spectral theorem, and $v_t=E((t-s)/2)v_s$ for $t\ge s$. Hence every $v_t$, $t>0$, is nonzero. [Word reflection and Gram][words] · [Time translation of word vectors][heat] · [Hierarchy time pair and coefficient][target]

Let $Y=sH$ and $X=e^{-Y}$ denote the spectral variables in the normalized vector $v_s/\|v_s\|$. For each fixed $c>0$,
$$
\frac{C(cs)}{C(s)}
=c^{-8}\frac{(cs)^8\log^2(1/(cs))C(cs)}{s^8\log^2(1/s)C(s)}
\left(\frac{\log(1/s)}{\log(1/s)-\log c}\right)^2
\longrightarrow c^{-8}.
$$
Consequently, for each integer $r\ge0$,
$$
\mathbb E_s[X^r]=\frac{C((1+r)s)}{C(s)}\longrightarrow(1+r)^{-8}
=\int_0^1 x^r\frac{(-\log x)^7}{7!}\,dx .
$$
The integral follows by $x=e^{-y}$ and seven integrations by parts. Polynomial density in $C[0,1]$ determines the limiting probability, which has no endpoint atom. Thus $X$ converges weakly to the density $(-\log x)^7/7!$ on $(0,1)$ and $Y$ to the density $e^{-y}y^7/7!$ on $(0,\infty)$. For $0<u<1$, the identity $v_s=E(us/2)v_{(1-u)s}$ gives the stronger, finite exponential moment and its limit
$$
\mathbb E_s[e^{uY}]
=\frac{\|e^{usH/2}v_s\|^2}{C(s)}
=\frac{C((1-u)s)}{C(s)}
\longrightarrow (1-u)^{-8}.
$$
In particular the first energy moments are uniformly integrable as $s\downarrow0$, so the energy convergence also holds in the Wasserstein distance $W_1$, the infimum of the mean absolute distance over couplings.

**Finite Wilson histograms.** Fix $s>0$ and the target table before choosing the finite translates. For the selected character use its positive prepared Wilson probability; the ordinary Wilson probability gives $S$. The signed coefficients of the finite polynomial are inserted together inside a squared reflected Gram measurement. The positions are rounded on the positive half and reflected at the same actual finite cut. Each finite list has first time $s/2$ or larger and admits a common choice of mesh, period and stencil margins. At fixed physical separations the unselected limits take the mesh limit at fixed period first, then the refined period limit. For the prepared character use its prescribed finite-probe approximation at fixed $s$ and bin accuracy. No uniform approximation down to $s=0$ is needed. [Positive finite preparation][prep] · [Wilson heat histogram review][hist] · [Finite physical trace lift][raw]

For $m\ge1$ heat bins at positions $k/m$, $0\le k\le m$, positive finite Gram data can be chosen so their normalized histogram is at $W_1$ distance at most $1/(2\sqrt m)+2/m$ from the continuum $X$ law. Conditional binomial sampling costs at most $1/(2\sqrt m)$ by its variance. For fixed $m$, choose the positive polynomial approximants and finite Gram tolerances to contribute at most $2/m$. Exact limiting Bernstein bin masses at fixed $m$ after the ultraviolet limit are
$$
\binom mk\int_0^1 x^k(1-x)^{m-k}\frac{(-\log x)^7}{7!}\,dx
=\binom mk\sum_{\substack{0\le j\le m-k\\\mathrm{binomial\ expansion}}}
 (-1)^j\binom{m-k}{j}(1+k+j)^{-8}.
$$

Map the finite bins to energy by $x\mapsto-\log\max(x,m^{-1/4})$. This also defines the energy assigned to the zero bin. The Lipschitz constant is $m^{1/4}$. For the exact continuum vector the clipping removes mean energy at most
$$
\int_{(\log m)/4}^{\infty}\Pr_s(Y>y)\,dy
\le\frac{C(s/2)}{C(s)}\int_{(\log m)/4}^\infty e^{-y/2}\,dy
=2m^{-1/8}\frac{C(s/2)}{C(s)} .
$$
The distance from the resulting finite energy histogram to the exact $Y$ law is therefore at most
$$
m^{1/4}\left(\frac{1}{2\sqrt m}+\frac{2}{m}\right)
+2m^{-1/8}\frac{C(s/2)}{C(s)} .
$$
Take $m\to\infty$ after the finite-probe accuracies at fixed $s$, then $s\downarrow0$. One can equally choose $s_j\downarrow0$ and $m_j\to\infty$ and realize each stage to the corresponding tolerance, since $C(s_j/2)/C(s_j)\to256$. The finite Gram data provide a positive estimator of the limiting chamber law; identifying an exact finite prepared transfer spectrum would require additional input.

**Energy support and Gram rank.** For $0<s<t$, denote the normalized spectral probability of $H$ at $v_s$ by $\nu_s$. The heat relation gives
$$
d\nu_t(E)=\frac{C(s)}{C(t)}e^{-(t-s)E}\,d\nu_s(E).
$$
The factor is strictly positive at every finite energy, hence all these measures have the same support. If that support had a finite upper bound $M$, then $sE\le sM$ in every one of them. The Gamma limit instead assigns probability $e^{-1}\sum_{\substack{0\le j\le7\\\mathrm{Gamma\ tail\ terms}}}1/j!>0$ to $(1,\infty)$. Thus the unscaled energy support of every $v_s$ is unbounded.

For any finite set of distinct nonnegative integer shifts, the normalized matrix of the vectors $E(is)v_s$ converges entrywise to $[(1+i+j)^{-8}]_{i,j}$. For coefficients $c_i\in\mathbb C$ its quadratic form is
$$
\int_0^1\left|\sum_{\substack{i\\\mathrm{chosen\ time\ shifts}}}c_i x^i\right|^2
\frac{(-\log x)^7}{7!}\,dx .
$$
A nonzero polynomial has finitely many zeros, and the density is positive throughout $(0,1)$. The limiting matrix is positive definite, and each such fixed finite set has full Gram rank for all sufficiently small $s$. This concerns the Euclidean stress trace of the pure October witness in the indicated chamber.

I verified the Git blob hashes of the 14 October files used for the word, quotient, chamber and trace identifications against tree `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. Exact rational checks at $m=1,2,4,8,16$ gave strictly positive Bernstein bin masses summing to one, with mean $1/256$ in every case.

[target]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean#L149-L175
[transfer]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace2/Transfer.lean#L229-L270
[readings]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c99027edd39227284a744e36524facffe67ffd1/n1/research/october_ym_majorana_20261124/october/OctoberUnselectedTraceTransfer.lean#L96-L143
[adjoint]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Null.lean#L159-L172
[theta]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Centered.lean#L63-L79
[phase]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Phase/Mixture.lean#L126-L147
[lift]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Lift.lean#L68-L78
[gram]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace/Estate.lean#L54-L80
[words]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Words.lean#L63-L66
[heat]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Dynamics.lean#L56-L64
[prep]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c99027edd39227284a744e36524facffe67ffd1/n1/research/october_ym_majorana_20261124/october/compact_phase_preparation.md
[hist]: wilson_heat_histogram_review.md
[raw]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c99027edd39227284a744e36524facffe67ffd1/n1/research/october_ym_majorana_20261124/october/OctoberWilsonTraceSites.lean#L13-L45
