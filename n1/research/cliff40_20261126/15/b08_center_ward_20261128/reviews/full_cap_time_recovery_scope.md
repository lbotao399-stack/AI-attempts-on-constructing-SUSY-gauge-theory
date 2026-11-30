# Full-cap time reconstruction and October slab ancestry

Independent AI review by OpenAI Codex for Issue #149 on input `ac355291ea965b011bb5c86a7747b83a3b0e8239`. I checked the [reconstruction and spectral examples](../physical_period/full_cap_time_recovery.md) against the [individual-spin fixed-band estimate](full_current_fixed_band_scope.md) and the [two-order upper norm](full_cap_current_columns.md).

**Polynomial and physical tails.** Put $t=N/3$, $n=t-\ell$ for fixed disjoint $\ell$ with disjoint neighbors, and let $A>1$ be the common physical band bound for $|m|\le1/2592$. For $q=1/(8A^3)$, $B=2A^2$ and $k=\lfloor nq/(2B)\rfloor\ge1$, the degree-$n-k$ polynomial in (2) is exactly the Taylor polynomial of $y^n$ at $y=q$. Its coefficient of $y^h$ follows by taking out $q^{n-h}\binom nh$ and summing $\sum_{j=k}^{n-h}(-1)^{n-h-j}\binom{n-h}j=(-1)^{n-k-h}\binom{n-h-1}{k-1}$. I independently verified all derivatives of orders zero through $n-k$ at the Taylor point for 528 pairs $1\le k\le n\le32$ using rational $q=2/17$.

For $q\le y\le B$, dividing by $y^n$ gives a binomial tail. Its relative error is bounded by $2^k(1-q/(2y))^n\le e^{-(1-\log2)nq/(2B)}\le e^{-nq/(8B)}$. For $y>B$ the remainder is between zero and $y^n$. Below $q$ its absolute magnitude is at most $2(2q)^n$. At $u=t+i$, $i=0,\pm1$, integrate against each complex plane direction's positive starting measure at $\ell+i$, of mass at most $Cg^2$. In the upper tail the two-order spectral weight carries $R^u/(1+R^N)\le B^{-(N-u)}$. The lower bound in the same **individual** spin direction is $cg^2A^{-(N-u)}$ at all three targets. The two relative tails are therefore at most constant multiples of

$$
(2q)^n A^{2t+1}=A^{2\ell+1}(4A)^{-n},\qquad
(A/B)^{2t-1}=(2A)^{-(2t-1)} .
$$

The last measured lag is $t-k+1=(1-q/(2B))t+O(1)$. The absolute coefficient sum is at most $(1+2q)^n$ by termwise expansion of the shifted powers. Even its highest coefficient is $\binom nk q^k\ge(nq/k)^k\ge(2B)^k$. Consequently the exponential approximation error holds for exact moments, whereas independent absolute input errors can be amplified exponentially by this polynomial.

**Products.** Splitting at $|\log R|=3\log(2A)$ costs at most $Cg^2(2A)^{-3(t-1)}$ outside the band for a shift by one. This is absorbed by the same-spin lower bound at $t$. Thus $G_\sigma(t\pm1)\le C G_\sigma(t)$ as quadratic forms. Conjugate the Hermitian matrix error by $G_\sigma^{-1/2}$ at its own target and use its operator norm to polarize the electric and full-current vectors. The mixed error is at most $Ce^{-cN}\sqrt{G_{\sigma,EE}(t)p_\sigma(t)}$, where $p_\sigma(t)$ is the full-current quadratic form. The identity $s_1+2\tau_1=\partial c_2$, $s_2+2\tau_2=\partial c_1$ cancels both quadratic $\tau$ terms before multiplication. Each resulting term contains one $c_i$ or $\partial c_i$ and one $\tau_i$. This gives the stated absolute error $Ce^{-cN}Z_N^2 c_2(t)^{3/2}\sqrt{\operatorname{tr}G_+(t)+\operatorname{tr}G_-(t)}$. Both histories use their reconstructed rows. An undeformed Ward sign still requires a numerical or analytic margin larger than all errors.

**Geometric equal-moment example.** Now $M$ counts the measured lags with their neighbors and $q=2M/(2M+1)$. The signed polynomial with paired roots $q^l,q^{N-l}$ has nonzero alternating coefficients $a_j$. The absolute-coefficient polynomial replaces both minus signs in each root pair by plus signs. Evaluating them at $q^u$ and multiplying by $2^{-u}$ gives $H(u),U(u)$ in the source. Reversing a pair of roots consequently gives the exact identities

$$
H(N-u)=(q^M/2)^{N-2u}H(u),\qquad U(N-u)=(q^M/2)^{N-2u}U(u).
$$

All measured signed sums vanish, and every diagonal atomic weight lies between $|a_j|/2$ and $3|a_j|/2$. The forward ratios lie in $(1/8,1/2]$ and their thermal reverses in $[2,8)$. A common rescaling of both fixtures gives uniformly bounded two-order mass; both diagonal directions keep a fixed positive fraction of that mass in this band. Separate two-state blocks for the two plane coordinates give zero off-diagonal entries. Reflection pairs each forward spin coefficient with the opposite spin in reverse.

For early lags $l\le(1/3-\epsilon)N+1$ all root distances from the target exceed $\epsilon N/2$ eventually. On $[t-1,t+1]$ the logarithmic derivatives of both $|H|$ and $U$ equal $\log(q^M/2)+o(1)$. For each of the $M$ earlier roots the summand before multiplication by $\log q$ has magnitude $O(q^{\epsilon N/2})$, and for each reflected root it is $1+O(q^{\epsilon N/2})$. Use $M|\log q|\le1/2$ and $M=o(N)$. The reflection factors above and their first derivatives are exponentially small. Centered differences then give, per fixture,

$$
\frac{|P|}{Z_N^2 c_2(t)^2}
=\left[\frac14\sinh^2\!\big(\log(2q^{-M})\big)+o(1)\right]
\frac{|H(t)|}{U(t)} .
$$

Indeed $c_2=2p$, with $p=2[U(t)+U(N-t)]$ in each spin, and the opposite numerators have magnitude $2|\partial p|\,|\partial[H(t)-H(N-t)]|$. Their common determinant is $-2Z_N^2p\,\partial p>0$. Taking logs in the exact product for $|H(t)|/U(t)$ loses at most $CM e^{-\epsilon N/(4M+2)}=o(N)$. If $M=o(N/\log N)$ this loss goes to zero. Since $2q^{-M}=2(1+1/(2M))^M\ge3$, the normalized magnitudes then have lower limit at least $4/9$ each, with difference at least $8/9$ in lower limit. I verified the paired-root identities, signs and six vanishing moments directly on a period-45 fixture, and the [archived replay](../physical_period/replay_full_cap_time.py) passed 924 polynomial checks and three two-sign fixtures. These abstract positive thermal spectra test information content; their construction supplies no Wilson field measure.

**October slab.** In the pinned October source I checked `Patch.radius`, the two endpoint frames in `StepData.connector`, the site and bond products in `StepData.likelihood`, the tag sum in `StepData.chosen`, and `Calendar.Fits.stepSlow` and `fitsPatch`. The files `Patch.lean`, `Block.lean` and `History.lean` are byte-identical in the two recovered source trees. If both endpoints of every retained bond lie in a coarse time interval, the ancestral interval expands from $[a,b]$ to $[L_i a-r_i,L_i b+r_i]$, with $r_i=(J_i+3)L_i$. Summing the unused tags preserves shared site tags on all retained bonds. Spatial wraps change none of these temporal bounds. At $h$ fitted steps the width is therefore at most $P_hd+2H$ in the [source notation](october_local_plaquette.md#propagation-to-the-actual-fine-cutoff).

Directly, $2H/N=2\sum_i(J_i+3)/N_i\le[3(J_h+3)+3/2]/N_h$, since the two geometric sums are $3/2,3/4$. Fit implies $N_h\ge100(J_h+3)\ge700$. For $d\le3N_h/10$ and $h\ge2$ the remaining distance to $t$ is at least $N(1/300-3/(2N_h))\ge N/840>3$, using $N\ge9N_h$. At one step the corresponding lower bound is $N/75>3$. This embeds the ancestral time slab and leaves a complete clover character outside it in every term of every original translated row. The center cancellation thus preserves the vacuum push on each stated terminal slab jointly with the entire fine adjoint field. It does not assert a common joint marginal for two separated slabs. The [Lean declaration](../OctoberInvisibleSlab.lean) verifies the push identity conditional on flip-invariance. The support calculation supplies that hypothesis. [Two-mass source and slab statement](../physical_period/two_mass_ward_response.md)
