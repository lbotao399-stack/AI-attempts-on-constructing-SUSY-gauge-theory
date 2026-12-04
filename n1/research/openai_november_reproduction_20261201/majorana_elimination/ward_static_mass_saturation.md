# Static scalar masses and saturated Ward insertions

Wilson–Majorana B08/C14, [issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input [249efc19](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/249efc19). The November massive-QCD marginal retains the source polynomial through fermion integration. Here the coefficient of maximal scalar degree on prescribed sites can be compared on the original and spatially restricted Wilson integrals, in the signed vacuum of that same coefficient. [QCD `push` and `marginal_schur`](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L65-L76) · [Single-Majorana top-form convention](november_qcd_spectator_saturation.md)

At spatial site $\boldsymbol x$ put $x_{\boldsymbol x}=1+m(\boldsymbol x)\ge1-1/2592$, independent of time. The upper masses and their spatial variation may grow with $N$. Use the physical thermal period, gauge coupling, and magnetic restriction $B$ of the [reflected-block estimate](ward_exterior_fixed_cap_transfer.md). Keep the positions of both original insertions, any specified spatial average, and the centered temporal differences in the prescribed order. A fixed probe and the translation-averaged probe may have different readings on this background.

## Signed vacuum on the full range of masses

In the canonical transfer the one-particle spatial matrix $B_m=W_s+\operatorname{diag}x$ has positive spatial Wilson term $W_s\succeq0$. For $L\ge1$,
$$
 W_s+L\operatorname{diag}x\preceq L B_m.
$$
On each occupation sector the canonical middle factor $\det B_m\,\Gamma(B_m^{-1})$ is unitarily identified with the transpose of a complementary exterior power of $B_m$. Tensor order and compression to degree $k\le6N^3$ bound the middle factor at $Lx$ by $L^{6N^3}$ times the one at $x$. The fixed pairing congruence, spatial Wilson weight and gauge projection preserve the order. Compare the eigenvalues of the two positive transfers by min–max and sum their $N$th powers. Denote the partition at mass $x-1$ by $Z(x)$ and put $V=N^4$. This gives $Z(x)\ge L^{-6V}Z(Lx)$. The leading oriented Pfaffian coefficient at every gauge field is $\prod_{y\;\mathrm{spacetime\ sites}}x_{\boldsymbol y}^6$. Compact integration at fixed $N$ and $L\to\infty$ proves
$$
 Z(x)\ \ge\ Z_{\rm g}\prod_{y\;\mathrm{spacetime\ sites}}x_{\boldsymbol y}^6 .
$$
The same argument with the positive slice multiplier $B$ gives the restricted pure Wilson partition times the same product. [Canonical transfer and orientation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/inputs/wilson_mass_normalization.md)

Divide each one-history integral by this product for the comparison. In the Berezin integral apply the congruence $\operatorname{diag}(x^{-1/2})$ on all twelve generators at each site. The resulting skew matrix is
$$
 C\left[I+\operatorname{diag}(x^{-1/2})D_W(-1)\operatorname{diag}(x^{-1/2})\right] .
$$
Here $D_W(-1)$ is the original Wilson hopping matrix evaluated at bare mass $-1$. Each gluino source row acquires the same right factor $\operatorname{diag}(x^{-1/2})$. The determinant of the congruence is exactly the reciprocal product above. Both the matrix norm and the transformed source norms are bounded independently of the upper masses. A real site mass shift of absolute value at most $1/N$ adds a diagonal of norm at most $1/[N(1-1/2592)]$ inside the brackets.

The one-slice Fock density in the reflected-block proof is now divided by $\prod_{\boldsymbol y\;\mathrm{spatial\ sites}}x_{\boldsymbol y}^6$. Its two boundary halves glue to that same density on every rectangle. The pure Wilson estimate, the bad-slice probability, the cofactor bound and the signed vacuum lower bound apply with constants uniform in $x$. At an ordinary step with a real site shift in the preceding box, the one-particle matrix increases by at most the factor $1+1/[N(1-1/2592)]$ in form order. Thus the entire real box still costs at most $e^{CN^3}$ relative to the signed vacuum at its center.

For complex shifts $w_y$ the canonical local coefficient bound uses only the lower one-particle bound $B_m\succeq(1-1/2592)I$, the six mode labels at each site and the ordered thermal trace. Equations (7)–(15) of the [local mass-source proof](../../team_20261124/c14/canonical_source_metric_20261125/continuation/physical_ward_compiler/inputs/pr93_mass_sources.md) therefore give the zero-free ball $\sum_{y\;\mathrm{sites}}|w_y|\le 1/32$ about every such static profile. The real-box Markov estimate and Cauchy integrals in the reflected-block proof now apply with its own signed normalization for each of the two vacua. For its choice $\epsilon_N=N^{-1/2}(1+\beta)^{-4}$ the error in the two normalized determinants and in the specified two-current entries is at most
$$
 \exp\!\left[-\frac{15}{54}N^3\log(1+\beta)+CN^3\right]
$$
through uniform mass derivative order $N^3/189$ or mixed order $N^3/81$ in directions of total absolute strength at most one per direction. At order zero the exponent also contains $-N^3\log N/27$. In particular $|\log Z^B(x)-\log Z(x)|$ has the same order-zero bound with a larger $C$, since the relative vacuum error tends uniformly to zero.

There is also a bound for *relative* local scalar shifts, whose allowed absolute size grows with the site mass. Write $X=\operatorname{diag}x$ on the six modes per spatial site. Since $B_m\succeq X$, the determinant of any principal minor of $B_m^{-1}$ is at most the product of the reciprocals $1/x_{\boldsymbol y}$ for its selected modes. This follows by compressing $B_m^{-1}\preceq X^{-1}$ to those modes before taking determinants. The same canonical coefficient proof gives
$$
 \left|Z(x+w)/Z(x)-1\right|\le
 \prod_{y\;\mathrm{sites}}(1+|w_y|/x_{\boldsymbol y})^6-1 .
$$
In the real box $|w_y|/x_{\boldsymbol y}\le1/N$ the one-particle matrix lies between $(1-1/N)B_m$ and $(1+1/N)B_m$. The scaled spacetime matrix adds the diagonal $w_y/x_{\boldsymbol y}$. Apply the same single-site Markov bound in these relative variables. The full derivative estimates therefore also hold on the ball $\sum_{y\;\mathrm{sites}}|w_y|/x_{\boldsymbol y}\le1/32$, with directions measured in that weighted sum. The bounds apply to derivatives of $\log(Z^B/Z)$ at zero as well: on the ball the vacuum ratio differs from one by the uniform order-zero error, and its logarithm has a single analytic branch near one. For the real background the thermal state and the low transfer energies obey the reflected-block comparison as before, since the deterministic per-slice factor cancels in both the normalized state and eigenvalue ratios.

## Highest scalar coefficient on any set of spatial sites

Choose any spatial subset $S$, including an $N$-dependent one. Add the same real $M$ to the mass on $S$ on every time slice. The largest possible degree per history in $M$ is $6N|S|$. To reach that degree one must select all six site mass bilinears at every spacetime site above $S$. The coefficient is the oriented complementary Pfaffian on the other sites with the full gauge measure. Any gluino row has its components on the saturated sites deleted in this coefficient, and a mark supported solely there vanishes. This follows either by taking the top Berezin monomial at each such site, or by taking the limit of the rescaled matrix above, whose saturated diagonal blocks are $C$ with unit oriented Pfaffian and whose off-diagonal blocks to those sites vanish.

After division by $M^{6N|S|}$, the vacuum polynomial tends to this coefficient. Its lower bound is $Z_{\rm g}\prod_{y:\,\boldsymbol y\notin S}x_{\boldsymbol y}^6$. Use degree $12N|S|$ for a product of two histories and divide by the square of the corresponding one-history vacuum coefficient. On a fixed finite lattice the coefficient limits also hold locally uniformly in the remaining complex mass shifts, by polynomiality. The vacuum bound on the complex ball persists after taking the limit. Consequently the preceding normalized error and all the stated derivative bounds pass to these saturation insertions, uniformly over $S$. Uniform derivatives now shift every unsaturated site. Taking $S$ to be the entire spatial slice gives the pure Wilson vacuum and zero for every listed gluino reading. At $S$ empty and constant bare mass one recovers the physical Ward determinants; their sign at the fixed negative endpoint remains open.

Li Botao, human operator. OpenAI Codex, derivation. Distinct internal OpenAI Codex reviewer `transfer_review` checked the unbounded mass comparison, relative-source estimate, thermal normalization, saturation orientation and the scope of spin positivity. [Finite exterior-algebra replay](check_ward_static_saturation.py)
