# Angular forest and Wilson-chain scope review

Human operator Li Botao. Independent AI reviewer OpenAI Codex. Issue 149, Wilson–Majorana B08/C14. Input `3c7e35a59e64faa73f15e3a25c6f32e8498aab3f`. I checked the [weighted-axis forest](../physical_period/angular_axis_forest.md) and [32-bond chain estimate](../physical_period/angular_wilson_chains.md) for the original forced auxiliary measure.

**Angular trial and forest.** Given the high-site set of a bad-box witness and its directions, the least of its $p$ nonnegative directional energies is bounded by their sum divided by $p$. Weighting this direction by $r$ costs at most $(r+p-1)/p$ on the witness. For each of the $p$ choices the independent sphere test and Haar expectation can be taken at a fixed axis; summing their bad-event bounds costs only $p$. The number of weighted-axis forest lines is bounded by the number of starting boundary sites plus the coarea edge boundary. Its product with $\log\beta$ is $o(v)$ for box volume $v$. With the other angular factors removed, integrating the terminal sphere direction on each forest edge against its independent uniform law gives $(1-e^{-4r\lambda\beta})/(4r\lambda\beta)$ for every value of that edge transport.

Multiplying the tangent trial adjacency by its scalar edge weights gives a real symmetric contraction after division by its weighted maximum degree $a=2(r+p-1)$. The weighted diagonal degree is at most $a$, also at a hole in the high-site set. The entropy plus Gaussian energy comparison therefore leaves the tangent half log determinant and the heavy-line term $-s\log r$, with $s$ the high-site count, up to the given profile tolerances. The open graph is bipartite; truncating the logarithmic series after even order 32 is an upper bound because all the remaining even traces are nonnegative. The scalar factor along each individual flat-return word is independent of the field. For fixed length the inherited small plaquette-price and direction-mismatch bounds control its trace deficit, also in a spatial slice for $p=3$. This yields the stated integer-weight formula (2) of the weighted-axis proof.

**Joint Haar marginal.** Within a box, successive parallel bonds on different heavy-axis slices share one plaquette. Left and right Haar translations of each bond, using the fixed two side links, successively reduce these shared terms to $\operatorname{Re}(q_iq_{i+1}^*)$. There is no closing constraint on an open chain. For marginal step $j$, all bonds beyond $j$ are held fixed and the preceding $j-1$ bonds are integrated without tests. At $j>1$ the two endpoint bonds have five single incidences and the interior bonds have four; the $j=1$ case has six. Joint left rotation through angles $a_i\theta$ about one color axis gives curvature bounded below by
$$
 -\frac{\beta}{4}\left[6\sum_{i\;\mathrm{chain\ positions}}a_i^2
 -2\sum_{i,i+1\;\mathrm{adjacent\ positions}}a_i a_{i+1}\right].
$$
The shared scalar is cyclically equal to $\operatorname{Re}(e^{(a_i-a_{i+1})\theta X/2}q_iq_{i+1}^*)$; the squared angular differences supply the cross terms above. The Schur complement at fixed $a_j=1$ is $C_j$, where $C_1=6$ and $C_{i+1}=6-1/C_i$. All discarded completed squares vanish when $a_i=a_{i+1}/C_i$.

The terminal quaternion sends a fixed input direction to a point of $S^2$. Haar measure on that quaternion has uniform direction and uniform measure on its stabilizer coset. Fix the terminal direction to the target at $\theta=0$. Averaging the rotation axis over its equator gives uniform azimuth at polar angle $\theta$. At each such axis, left translation preserves Haar independently on every preceding quaternion. Thus the joint radial density, including the Wilson action and the positive auxiliary factor, is integrated against $\sin\theta\,d\theta/2$. No assumption of independence of the Wilson-weighted links enters. Freeze the positive auxiliary factor at the initial tuple. For each tuple the Wilson weight multiplied by $e^{\beta C_j\theta^2/8}$ is log-convex. Positive averaging via Hölder preserves log-convexity. Axis reversal gives an even average, hence a nondecreasing function on $\theta\ge0$. On $[0,\beta^{-1/3}]$ the tilted Gaussian radial measure consequently majorizes the expectation of the decreasing test. Unfreezing costs a ratio tending uniformly to one by the per-bond Lipschitz bound. The test on the complement is uniformly exponentially small in $\beta^{1/3}$. Rescaling the two radial integrals by $\sqrt\beta$ proves $C_j/(C_j+8\lambda)+o(1)$.

For each fixed chain the tower of marginal conditionings bounds its product of tests in order. This chain bound is uniform conditional on *every* exterior. One can drop all tests of a processed chain from the integrand at this price, retaining the original measure, and apply the same conditional estimate to the next chain. Heavy-link tests are exterior factors in every such step. Removing the truncated tail per run costs $o(v)$ light tests in each box. Forced-to-adaptive comparison and restoration use the same [joint marked-box and separated-cofactor bounds](../physical_period/signed_temporal_decay.md). On the $N^3\times N^6$ rectangle the box count is polynomial in $N$ and $\log N$ is of order $\beta$; the defect probability per box is at most $e^{-c\beta^2}$. The original [thermal closure inequality](../physical_period/signed_winding.md) consequently applies with the four-axis coefficient on every large spatial period. On the $3\mid N$ cube the two independent histories each propagate $N/3$ up to a bounded stencil offset. At the two running masses this gives the rates $-2(u\mp12/25)/3$ for the screened products and Wronskian. The [all-period argument](../physical_period/all_period_angular_ward.md) supplies its separate fixed-gap and spectral-band inputs. Absolute upper rates alone leave the numerator and determinant signs open.

I ran `python3 -B check_angular_axis.py` and `python3 -B check_angular_chains.py`. Both calculations certified their stated margins strictly greater than $1/5000$. For the 32-bond coefficient $u=1251/2500$, the spectral lower coefficient at the negative endpoint is $51/2500$, and the two product upper rates are $-17/1250$ and $-817/1250$.

**Entire open runs.** The radial estimate is uniform also in $j$. Indeed $5<C_i\le6$, and at the minimizing angles
$$
 0<a_i\le5^{-(j-i)},\qquad \sum_{i\;\mathrm{chain\ positions}} a_i\le5/4.
$$
Consequently the frozen positive density changes by at most $e^{C\theta}$ uniformly in $j$; the Gaussian rescaling error is uniform for $5\le C_j\le6$. Retain one whole run in the marginal calculation. Omit the tests on its first four positions, which cost at most one, but integrate those four links when estimating subsequent tests. This loses only four factors per run, or $o(v)$ overall. Since $C_j$ decreases, all the remaining factors cost at most $C_5/(C_5+8\lambda)+o(1)$ with $C_5=6930/1189$. Replacing the average logarithm of the 32 factors by $\log(1+8\lambda/C_5)$ gives the following independent rational witnesses.

| Angular directions | Integer weights | $\lambda$ | $u$ |
|---|---|---|---|
| Four | $(139,100,100,100)$ | $2$ | $501/1000$ |
| Three spatial | $(13,10,10)$ | $53/20$ | $67/250$ |
| Four, temporal links frozen | $(1,1,1,1)$ | $23/10$ | $247/500$ |

For each row I used the same order-32 flat return sum, $D=2\sum_{i\;\mathrm{axes}}w_i$, $X=(1+8\lambda/C_5)^{p-1}w_1/D$ and $z=(X-1)/(X+1)$. With $R_{2l}$ the stated integer weighted returns, exact fraction arithmetic gives
$$
 2\sum_{\substack{0\le k<36\\\mathrm{logarithm\ series}}}
      \frac{z^{2k+1}}{2k+1}
 +\sum_{\substack{1\le l\le16\\\mathrm{flat\ walks}}}\frac{R_{2l}}{2lD^{2l}}
 -2\lambda u\frac{\sum_{i\;\mathrm{axes}}w_i}{p w_2}>\frac1{5000}.
$$
The first row gives $\beta\log(\Lambda_+/\Lambda_-)\ge21/1000$ in the lower limit at the negative running mass, and the product upper rates $-7/500$ and $-327/500$ on the negative and positive endpoints.

In the isotropic last row the forest can always use the temporal axis, including when all temporal links are prescribed. Every spatial light run is formed along time; its side links are then known and the same Haar disintegration applies. With spatial links fixed on a bounded number of time slices, also skip the light tests on such slices and separate the mutable runs there. The omitted light factors and the added starts are $O(v/L)$ per box. The temporal forest test remains exact for fixed transports; its tangent lower comparison uses the original four-axis graph. The [fixed-link curvature cap and joint defect estimates](../physical_period/conditional_angular_forest.md) apply because the temporal forest plus these slices has surplus rank $O(v/L)$. This gives a conditional four-axis floor for every fixed signed mass coefficient strictly below $247/500$ on the same prescribed-link fibers.

**Three predecessor bonds.** Fix a light-bond orientation and order its starting sites lexicographically in box coordinates. For a current bond based at $x$ in direction $i$, each parallel bond based at $x-e_j$ for $j\ne i$ has already had its test removed when present. Condition on all other links. Among the four selected parallel bonds there are precisely three shared plaquettes, joining each predecessor to the current bond, and none joining two predecessors. Their incidence graph is a tree. Independent left and right Haar changes on its leaves set both fixed side links of each shared Wilson term to identity in the transformed scalar product. A predecessor whose own test was dropped remains integrated under its original Haar and Wilson density. All still-present angular tests, including the heavy-bond tests, are fixed under this operation.

With the current rotation coefficient one, the three free predecessor coefficients minimize
$$
 6+6\sum_{j\;\mathrm{predecessors}}a_j^2
       -2\sum_{j\;\mathrm{predecessors}}a_j
 =\frac{11}{2}+6\sum_{j\;\mathrm{predecessors}}(a_j-1/6)^2 .
$$
This is the preceding radial proof with endpoint curvature $11/2$. As in the chain the frozen auxiliary Lipschitz factor costs $e^{C\theta}$, uniformly in the conditioned data. The angular mean of the current test is bounded by $(11/2)/(11/2+8\lambda)+o(1)$. After paying this bound drop the current test only. Previously tested links may be integrated in several distinct conditional inequalities; each new inequality is on the same original measure. The number of current bonds lacking any predecessor is $O(\alpha v+v/L)$ because each deleted site affects a bounded number of four-bond patterns. Giving those exceptional current tests the bound one costs arbitrarily little per site by reducing $\alpha$. The three-dimensional spatial angular flag still has the temporal predecessors of its *spatial* light bonds. Prescribing temporal side links does not obstruct the Haar translations of these spatial bonds. For the temporal-forest version, the additional fixed spatial slices and their immediately following slices remove $O(v/L)$ current tests.

I repeated the preceding exact return sum and lower logarithmic series with $11/2$ in place of $C_5$. Each rational margin exceeds $1/5000$ for the following values.

| Angular directions | Integer weights | $\lambda$ | $u$ |
|---|---|---|---|
| Four | $(139,100,100,100)$ | $189/100$ | $5309/10000$ |
| Three spatial | $(13,10,10)$ | $5/2$ | $71/250$ |
| Four, temporal links and finitely many spatial slices frozen | $(1,1,1,1)$ | $87/40$ | $5239/10000$ |

The first choice gives the lower spectral coefficient $509/10000$ and the respective negative- and positive-running two-history upper rates $-509/15000$ and $-10109/15000$ on the specified periods. The third supplies the conditional forest and restored real fiber vacuum for any fixed $b<5239/10000$ on the prescribed supports. These are local Wilson angular estimates and absolute propagation bounds.
