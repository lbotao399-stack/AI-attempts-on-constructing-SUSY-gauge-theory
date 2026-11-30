# Independent review of the mixed observed Ward response

Issue 149, Wilson–Majorana B08. I checked the [mixed response proof](observed_ward_response.md), input blob `eaa19fc300f6a4715fb33fd35da713c10aee7a8f`, with the original marked October transition, fine thermal Wilson–Majorana weight and physical Ward rows.

**Fixed integration variables.** The [October step][block] first selects one shared tag at each site, then one predictor tag on each bond conditional on its connector. The connector uses the chosen frames of both endpoints. For a fixed incoming field and all tags the transition to the outgoing link variables has density
$$
 \prod_{e\ {\rm outgoing\ bonds}}
 (\mathrm{penaltyZ})^{-1}
 \exp[-(\beta_i\,\mathrm{penalty})\,\mathrm{price}(V_e P_e^{-1})].
$$
Here $V_e$ and $P_e$ are the output and the actual shared-frame prediction. The frame and conditional predictor probabilities depend on the input and fixed step data. The stiffness argument of the displayed exponential does not occur in either tag mass. Form the reference measure on every incoming and intermediate raw link and on all tags, with the terminal gauge field prescribed. The reference contains the *central real* fine Wilson exponential, all actual tag masses, real one-bond normalizers and noise factors. A deterministic fine-link pin only removes a Haar integration. Both the unnormalized physical row and its vacuum are integrated against this same positive finite measure, including tag branches of zero weight. No inversion of an auxiliary noise sampler or differentiation of a tag selection is required.

In the coupling direction of the source, $a_i$ is the slope of the **effective** outgoing stiffness $\beta_i\,\mathrm{penalty}$ in the published step. If instead the bare argument $\beta_i$ is varied, its derivative is multiplied by that fixed penalty. After cancellation of the deterministic normalizers between physical row and physical signed denominator, the change on the reference measure is $e^{-wH}$. A fine plaquette and each positive output bond contribute at most two in absolute price. With $V=N^4$, ratio three in four dimensions and $|a_i|\le C$, the outgoing contribution is at most
$$
 8CV\sum_{\substack{1\le i\le k\\\mathrm{outgoing\ layers}}}81^{-i}
 =\frac{CV}{10}(1-81^{-k}).
$$
Adding the $6V$ Wilson plaquettes proves the source bound $(12+C/10)V$. Cancellation works equally for the density of a normalized physical row at a fixed history relative to this central real reference. For each finite cutoff the normalized functions at real couplings therefore possess the holomorphic continuation used below.

**Mass-polynomial bound.** At fixed couplings and fixed output, let $f$ denote the history polynomial of the vacuum or its original two-fermion coefficient. Its degree is at most $d=6V$, including singular configurations. Its norm is the integral of its absolute value against the same positive reference. At a real mass $s$ in a closed interval of length $\rho$, define the test of modulus at most one by the conjugate phase of $f^{(j)}(s)$ where that derivative is nonzero and by zero elsewhere. After fixing this test, the real part of its integral against $f(x)$ is a real polynomial in $x$ of degree at most $d$. Its $j$th derivative at $s$ equals $\|f^{(j)}(s)\|_1$. On the entire interval its absolute value is bounded by $\sup_x\|f(x)\|_1$. Scalar Markov on that closed interval, iterated $j$ times, gives $(2d^2/\rho)^j\sup_x\|f(x)\|_1$, including at either endpoint. This applies to complex spin coefficients through the real norming polynomial. It avoids the unjustified interchange of a pointwise-in-history maximum with an integral. Finite Taylor expansion then bounds the complex increment by $(e^{2d^2|v|/\rho}-1)\sup_x\|f(x)\|_1$.

**Normalization and decay.** The [observed forest calculation](observed_terminal_forest_review.md) gives the bounds $\int|\operatorname{Pf}|\le2Z_m$ and $\int F_1\le C\beta Z_m$ on the original vacuum and two-unit-row comass at every test mass in the strict strip. Here $Z_m>0$ is its physical signed density, with the same pins and observed field. Differentiating the original mass polynomial inserts at most $6V$ on-site pairs. Thus $|\partial_m\log Z_m|\le C_2\beta V$, uniformly before choosing the inward mass interval $I$ of length $\rho=(\beta V)^{-1}$. It follows that $Z_x/Z_m\le e^{C_2}$ for $x\in I$. This uses only the fixed mass gap between the strip coefficient and the certified angular coefficient at the fixed real coupling. Choose the cutoff sufficiently large after fixing that gap.

Split the complex vacuum increment into $(e^{-wH}-1)f(m)$ and $e^{-wH}[f(m+v)-f(m)]$. At $|w|(12+C/10)V\le\epsilon$, $|v|d^2/\rho\le\epsilon$, the ratio of its absolute integral bound to $Z_m$ is at most $2(e^\epsilon-1)+2e^{C_2+\epsilon}(e^{2\epsilon}-1)$. A sufficiently small fixed $\epsilon$ makes this less than one half. The absolute normalized complex row is therefore bounded by
$$
 2e^{C_2+3\epsilon}\sup_{x\in I}
 \frac{\text{integral of the absolute original row coefficient at }x}{Z_x}.
$$
It is the real interval supremum, or the corresponding uniform row estimate, that enters derivative inequality (4). A central row can vanish with a nonzero derivative. Replacing its mass by any $x\in I$ shifts $\beta m$ by at most $1/V$. The real exponential bound thus retains its fixed strict temporal margin uniformly on this interval. Dividing before the two Cauchy integrals is legitimate on the whole complex polydisc; Fubini also bounds the integral of the absolute derivative of the normalized density. The growth condition in the source follows from $d^2/\rho=36\beta N^{12}$ and $\beta/\log N$ having a positive finite limit. For two independent histories one takes the product of their own observed signed vacua and uses the common complex parameters. This gives twice the row exponent. The argument leaves the sign and lower margin of the two fitted products open.

[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L38-L75
