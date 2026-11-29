# Independent review of the range of suppressed mass coefficients

Li Botao, human operator. OpenAI Codex, independent AI reviewer transfer_review. Task cliff40-15, Issue 149, Wilson–Majorana B08.3. Fixed-k path observation by this reviewer; growing-band theorem proposed by the coordinating author. I checked the complete raw two-current at one of the times $u=N/3,N/3\pm1$, the original mass translation and the growing range of indices against the [source mass polynomial and propagator](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6e6b8a885167a7d4005d531344b4b8f713c34380/n1/research/cliff40_20261126/15/b08_theta_interface_control/scope/absolute_original_determinant_anchor.md).

Write $V=N^4$ for the number of sites, $z=m+4$, and $H=zI-D_W(m)$ for the mass-independent hopping operator. For $|z|>8$, the adjoint shifts including the seam have norm one, as do their spin projectors. The convergent Pfaffian and inverse expansions then extract coefficients of the original complete Berezin polynomial. If $a$ is the total length of all closed words from the Pfaffian, the absolute sum of their weights is bounded by the degree-$a$ coefficient of
$$
 \exp\left[6V\sum_{\substack{n\ge1\\\mathrm{word\ lengths}}}
 \frac{(8/z)^n}{n}\right]=(1-8/z)^{-6V}.
$$
There are at most $V8^n$ rooted length-$n$ words, each spin-color trace has modulus at most twelve, and the Majorana logarithm contributes the factor $1/2$. This argument takes absolute values after expanding in actual closed words, so the link support of each summand is available. At degree $a$ the majorant is $8^a\binom{6V+a-1}{a}\le (56V)^a$ for $a\le V$.

Choose temporal orientation along the arc from the point probe to the sink. At open length $u+b<N-u$, every contributing lifted path ends at temporal displacement $u$ and has at most $b$ steps other than the preferred forward step. With the probe fixed each path fixes its spatial endpoint; the original spatial sink sum is already included. The count at that length is at most
$$
 \sum_{\substack{0\le l\le b\\\mathrm{exceptional\ steps}}}\binom{u+b}{l}7^l
 \le(1+7(u+b))^b\le (8V)^b .
$$
Every one of the $u$ straight-arc time cuts is crossed by the open path. There are at most $a+b$ additional incidences to spend on these cuts. At least $u-a-b-2$ cuts contain one open adjoint bond, no loop bond and no endpoint clover. The two excluded cuts allow the full electric leaves; the magnetic leaves impose no extra cost. Select the unique temporal bond on each remaining cut. No action plaquette contains two selected bonds since they lie on different cuts. Condition on every other gauge link. The exact normalized expectation of each selected adjoint bond has operator norm bounded by $\rho=6\beta/(6\beta+4)$, for either bond orientation. Each matrix occurs once in the full word; integration replaces it at its original position. The spin projectors, seam signs, complete clover contractions, and the loop trace bound survive this operation. The remaining fixed spin and clover norms cost a constant independent of $a,b,N$.

Set $d=6V-1-u-k$ for the original mass degree. In $z=m+4$ the degree deficit is $a+b$. The shift to $m^d$ consumes $j=k-a-b\ge0$ additional powers, with coefficient $4^j\binom{6V-1-u-a-b}{j}\le(24V)^j$. Summation over triples, bounded by the multinomial expansion of $(56V+8V+24V)^k$, gives a constant times $(88V)^k\rho^{u-k-2}$ for the absolute degree-$d$ coefficient divided by the *pure-gauge* partition function. The full physical Berezin integrand need not be positive.

For $0\le k\le N/(1000\log^2N)$ and $\beta=4\log N$, $\log\rho\le-1/(6\log N+1)$. Uniformly in the allowed $k,u$ the limit inferior of the negative logarithm of this majorant multiplied by $\log N/N$ is at least
$$
 \frac1{18}-\frac4{1000}=\frac{58}{1125}>\frac1{40}.
$$
This proves the proposed eventual $C e^{-N/(40\log N)}$ bound. For a centered difference, the earlier endpoint gives the maximum mass degree; the later endpoint has deficiency $k-2$ and contributes only when $k\ge2$. The finite number of readouts and their coefficients preserve the estimate. This is uniform suppression of a growing range of highest mass coefficients. Evaluating the physical mass near the origin also involves the lower coefficients. Endpoint signs and tuned masses remain open.
