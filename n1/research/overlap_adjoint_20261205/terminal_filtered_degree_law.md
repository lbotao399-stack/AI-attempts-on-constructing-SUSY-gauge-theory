# The filtered joint law of the gauge field and terminal source degree

Issue #305, input main `0dc1e61d49774492b7f992d01f386402136871b4`. Use the original half overlap $D$, physical coisometric row map $Q_b$, rank $r=12\cdot32^4$, $N=32b$, volume $V=N^4$, and $\beta=4\log N/K_0$ with fixed $K_0>0$. The centered source strength is $0\le x\le1$, including the physical strength $x_b=2/(b+1)$. Retain the fine singular values through $h=\beta^{-1/20}$ in the terminal skew covariance. For every strength, the resulting joint probability of the gauge field and the source degree differs from the original law by at most $C_r x\beta^{-1/20}$ in total variation at all sufficiently large cutoffs. The same estimate holds for signed tests of supremum norm one. The vacuum factor, exact kernel residue and physical contact in this statement keep their original values.

### Trace cost of the omitted band

Use the original [positive source polynomial](terminal_quadratic_response.md) $F_U(x)$ at field $U$. If $Q_b$ fails to detect the entire fine kernel, set both polynomials identically zero there. Otherwise let $d=\dim\ker D$, $H=Q_b\ker D$, and $K$ be the compression to $H^\perp$ of $Q_b[D^+-(1-\Pi_0)]Q_b^*$, where $D^+$ is the inverse on the orthogonal kernel complement extended by zero and $\Pi_0$ is the kernel projection. The filtered $\widehat K$ inserts the fine spectral projection $\mathbf1_{(0,h]}(|D|)$ into the middle factor. Both skew matrices commute with the original antiunitary and anticommute with chirality. In increasing order their singular values therefore occur in quartets, including zero since $4\mid (r-d)$ and all positive singular values have multiplicities divisible by four. Write $k_i,\widehat k_i$ for one entry of each quartet, $1\le i\le (r-d)/4$. Including zero quartets makes these lists equally long. The [original kernel residue](terminal_spectral_window.md) $A_U$ gives
$$
 F_U(x)= A_U x^{d/2}\prod_{i\ {\rm quartets}}(1+x^2 k_i^2),\qquad
 \widehat F_U(x)= A_U x^{d/2}\prod_{i\ {\rm quartets}}(1+x^2 \widehat k_i^2).
$$
Here $A_U$ is the product of the square roots of the positive fine singular values times $\det_H(Q_b\Pi_0Q_b^*)^{1/2}$. At $x=0$ the polynomials agree exactly with the original vacuum $p_0$.

Write $L_U=\|D Q_b^*\|_{\rm HS}^2/r$ for the mean row energy. On a fine singular value $\sigma>0$, the absolute skew inverse equals $\sqrt{\sigma^{-2}-1}$ by the Ginsparg–Wilson circle. On $\sigma>h$ it is at most both $h^{-1}$ and $\sigma^2 h^{-3}$. If $M$ denotes this omitted normal skew operator, the polar factorization and the Hilbert–Schmidt product inequality give $\|Q_b M Q_b^*\|_1\le\operatorname{Tr}Q_b |M|Q_b^*$. Orthogonal compression only decreases trace norm. Consequently
$$
 \|K-\widehat K\|_1\le r\min(h^{-1},L_Uh^{-3}).
 \tag{1}
$$
The [physical row-energy estimate](terminal_row_spectrum.md) gives $L_U\le C[b^{-1}+(E/V)^{1/5}]$, where $E=S_W/4$. On the original action shell $\beta E/V\in[L,U]$ of the [source tail estimate](massless_source_action_range.md), (1) is at most $C_r(\beta^{3/20}/b+\beta^{-1/20})\le C_r\beta^{-1/20}$. Here $L,U$ denote the fixed endpoints of the shell. On its complement (1) is at most $r\beta^{1/20}$.

The ordered quartet lists satisfy $\sum_i|k_i-\widehat k_i|\le\|K-\widehat K\|_1/4$. To check the trace-norm inequality, follow the Hermitian path $i[(1-s)K+s\widehat K]$. Its ordered real eigenvalues are Lipschitz in $s$. At each differentiability point the eigenvalue slopes on an eigenspace are the eigenvalues of the compression of $i(\widehat K-K)$ there, by Hermitian first-order perturbation. The sum of their absolute values is bounded by $\|K-\widehat K\|_1$, since the sum of the trace norms of the diagonal blocks is at most the full trace norm by its dual characterization. Integrate in $s$. Taking absolute values of the endpoint spectra and sorting can only reduce the sum of absolute differences, by the elementary ordered matching inequality. Each distinct slot of the resulting ordered quartet lists accounts for four singular coordinates. Since $|d\log(1+x^2 k^2)/dk|\le x$, at positive $F_U(x)$
$$
 \left|\log\frac{\widehat F_U(x)}{F_U(x)}\right|
 \le\frac{x}{4}\|K-\widehat K\|_1 .
 \tag{2}
$$

### Joint law and response

Conditionally on a field of positive weight, let the original quartet occupations be independent Bernoulli variables with probabilities $q_x(k_i)=x^2k_i^2/(1+x^2k_i^2)$. Add their sum to $d/4$ to get $j$. Indeed $F_U(\sqrt{s}\,x)/F_U(x)$ is the probability generating polynomial in $s$ of this $j$, including detected exact kernels. The filtered occupations replace $k_i$ by $\widehat k_i$. Matching the increasingly ordered quartets and using the same uniform draw for each pair bounds the conditional probability of any disagreement by
$$
 \sum_{i\ {\rm quartets}}|q_x(k_i)-q_x(\widehat k_i)|
 \le\frac{x}{4}\|K-\widehat K\|_1 ,
 \tag{3}
$$
because $|q_x'(k)|\le x$. This couples the full occupation vectors. Fields of zero weight under both laws may be omitted.

Use $d\mu_\beta$ for the original gauge weight including all collars and $F_N(x)=\int F_U(x)d\mu_\beta$. Let $\nu_x$ be the unnormalized joint measure obtained from $F_U(x)d\mu_\beta$ and its conditional occupations, and $\widehat\nu_x$ the analogous filtered measure. At the physical strength $F_U(x_b)=[(1+b^{-1})/2]^{-r/2}T_b$ with original top density $T_b$. For all $0\le x\le1$, the positive coefficients and degree at most $r/2$ in $x$ give $F_U(x)\le x_b^{-r/2} F_U(x_b)$. The [absolute original source tail](massless_source_action_range.md) at degree $r$ thus yields
$$
 \int_{\beta E/V\notin[L,U]} F_U(x)\,d\mu_\beta
 \le 2(1+1/\sqrt2)^r 2^{r/2}x_b^{-r/2} e^{-2V} Z_0 ,
 \qquad Z_0=F_N(0).
 \tag{4}
$$
For a signed measurable test $g$ of the field and the occupation vector with $|g|\le1$, the conditional change of the test expectation is bounded by twice the disagreement probability in (3). Its unnormalized change from the weight itself is at most $|\widehat F_U-F_U|$. On the shell, (1)–(3) bound the two together by $C_r x\beta^{-1/20}F_U(x)$. On the complement their sum is bounded by $C_r x\beta^{1/20}e^{r\beta^{1/20}/4}F_U(x)$, using $e^u-1\le u e^u$ for $u\ge0$. Since $x_b^{-r/2}\le b^{r/2}$, (4) bounds that integrated complement by $x e^{-V} Z_0$ for all sufficiently large $N$. Therefore
$$
 \sup_{|g|\le1}\left|\int g\,d(\widehat\nu_x-\nu_x)\right|
 \le C_r x\beta^{-1/20}F_N(x)+x e^{-V}Z_0 .
 \tag{5}
$$
At $x=0$ all terms coincide exactly. Applying (5) also to $g=1$ and using $F_N(x)\ge Z_0$ shows that, upon division by each law's own mass, the signed-test supremum is bounded by $C'_r x\beta^{-1/20}$. It bounds the joint total variation distance and applies in particular to every signed gauge spectator depending also on $j$. On the physical sequence the error is at most $2C'_r\beta^{-1/20}/(b+1)$.

For $x>0$ the original mean degree and variance obey $x\partial_x\log F_N(x)=2\mathbb E_xj$ and $(x\partial_x)^2\log F_N(x)=4\operatorname{Var}_xj$ by differentiating its nonnegative finite polynomial; the same identities hold for the filtered integral. Since $0\le j\le r/4$, (5) after normalization bounds the error in both the logarithmic source response and its susceptibility by $C''_r x\beta^{-1/20}$. Bounds (2) and (3) are conditional on one field, (5) is in units of the original tilted integral, and only the exceptional shell contribution in (5) is already in vacuum units. The size of $F_N(x_b)/Z_0$ remains undetermined.

Signed by OpenAI Codex, independent derivation `thermal_scope`.
