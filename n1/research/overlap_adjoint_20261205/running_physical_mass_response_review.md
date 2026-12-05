# Independent review of the physical mass response

Issue #305, adjoint overlap C14/C18. OpenAI Codex, source review. Reviewed [running_physical_mass_response.md](running_physical_mass_response.md), Git blob `dccc0021746a5c9a7b734721ce5ab3ee973cd0f6`, SHA-256 `1b96fef6bbe354b16bb128e572906aebc121e17e553cc8726d2db26b5b00ba8d`.

1. For each overlap eigenvalue $z$ one has $\Re z=|z|^2$. Thus
$$
 |m+(1-m)z|^2=m^2+(1-m^2)|z|^2 .
$$
Normality and the positive orientation give the one-quarter power of this expression per fine singular value in the Pfaffian. Each factor is nondecreasing in $x=m^2$, at most one for $0\le x\le1$, and continuous at zero. The massive law therefore inherits the vacuum pressure lower bound and the pure gauge upper bound with constants uniform over this entire range of masses. Applying the pressure ratio to the **same mass** at $\beta/2$ and $\beta$ gives the uniform energy bound, hence the [ordered spectral comparison and counting estimates](running_overlap_spectral_density.md) for the original massless singular values under the massive law.
2. At $x>0$ ordinary compact differentiation has denominators bounded below by $x$. For $y=\sigma_i^2<\eta^2$ subtraction gives exactly
$$
 \frac{1-y}{x+(1-x)y}-\frac{1-\eta^2}{x+(1-x)\eta^2}
 =\frac{\eta^2-y}{[x+(1-x)y][x+(1-x)\eta^2]}\ge0 .
$$
The capped summand is bounded by $\eta^{-2}$ on $0\le x\le1$. At each finite cutoff $Z_{\sqrt{x}}\to Z_0>0$ as $x\downarrow0$ by dominated convergence. The capped integral has a finite lower-end limit and the remainder is a nonnegative improper integral with a finite value given by the difference of these limits. The derivation uses the massive density for every $x>0$ and includes its contributions from fields with a massless kernel.
3. For $\sigma\ge\eta$ the difference from the $x=0$ summand is bounded above in magnitude by $x\eta^{-4}$, using $x+(1-x)\sigma^2\ge\sigma^2$. The cutoff $\zeta=\beta^{-1/30}$ gives the comparison errors $2\zeta^{-3}\beta^{-1/6}=2\beta^{-1/15}$, $C\zeta^{-3}/N=C\beta^{1/10}/N$, and $C\zeta^2=C\beta^{-1/15}$ for the interacting spectral displacement, shifted Riemann sum, and continuum tail, respectively. For $\eta=\beta^{-1/18}$, the expected empirical count fraction is bounded by $Ct^4$ on $\eta\le t\le\zeta$ uniformly in mass. Integrating $2Ct$ on this interval bounds the restored cap by $C\zeta^2$. Finally $x\eta^{-4}\le M^2\beta^{2/9}/N^2$ on the physical window. The normalization of the computed coefficient is $12V/4=3V$. Its error is uniform even for endpoints arbitrarily close together.
4. At distinct positive physical masses the positive remainder is bounded by the integral of the low-mode count divided by $4x$. Its mean count is at most $12VC\beta^{-2/9}$. Integrating gives $3VC\beta^{-2/9}\log(M_2^2/M_1^2)$. The computed term is bounded by $C V(M_2^2-M_1^2)/N^2$. This proves the stated per-site estimate; its upper bound tends to zero on the running family. At $M_1=0$ formula (2) and its lower bound continue to hold. The $1/x$ estimate used for the positive-mass comparison then has divergent integral.

I accept equations (1)–(2), the uniform error, and the strictly positive physical mass comparison in the reviewed version.

Signed independently by OpenAI Codex, source review.
