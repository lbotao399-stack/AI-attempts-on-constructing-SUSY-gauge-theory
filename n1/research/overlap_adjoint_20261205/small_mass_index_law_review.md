# Independent review of the small-mass index law

Issue #305, original thermal adjoint overlap. I checked [the mass-slope manuscript](small_mass_index_law.md), Git blob __a9bbe4b292cc9080d86b6953c174e432c9745a70__, against the [saturation estimate, equation (1)](full_chiral_saturation.md), blob __8a588c150559a6fea12a66a8c7740a39c4cb06f9__, and the [capped pressure, equation (4)](massless_relative_pressure.md), blob __777dfc5251be59316e85106afe00d310b7b64253__.

### Sector normalization and uniform differentiation

In the zero-center background, nonreal overlap eigenvalues come in conjugate pairs, each of even multiplicity. Both null chiralities have even dimension and their difference is divisible by four, so the total nullity is divisible by four. The dimension remaining at unit singular value is consequently divisible by four as well. The quartet formula for the mass $m$ thus holds including $u_i=0,1$. At signed index $4k$ there are at least $|k|$ zero quartets. Writing $y=m^2$, every one of the removed factors equals $y$, so the quotient $G_U(y)$ is a polynomial in $y$ with nonnegative coefficients. At $y=0$ it vanishes on every excess-kernel stratum. On the minimal stratum it equals the full reduced Pfaffian. [Mass spectrum](spectral_mass.md) · [Index congruence](nonabelian_center_index.md)

The chiral rank is $6\cdot32^4=6{,}291{,}456$, so its saturation theorem covers $1\le |k|\le1{,}572{,}864$, including the equality case and either index sign. The physical strength is $x_b=2/(b+1)\le1$. The positive chiral coefficient $B_{|k|}$ vanishes outside the matching minimal-kernel stratum and on it satisfies $B_{|k|}\le G_U(0)$ since the projection volume is at most one. Thus
$$
 e^{-C_k V\beta^{-1/40}}
 \le x_b^{2|k|}\frac{\int B_{|k|}\,d\mu_\beta}{Z_0}
 \le \frac{\int_{q=k} G_U(0)\,d\mu_\beta}{Z_0}.
$$
At $k=0$ the right side equals one since $p_0$ vanishes at any exact zero. There is no claim here that other sectors have zero measure.

On the trajectory of the manuscript write $\eta=\beta^{-1/30}$ and $p_\eta^{\rm cap}=\prod_i\max(u_i,\eta^2)$. For each $0\le y\le m_N^2$ an undeleted factor satisfies
$$
 u_i+(1-u_i)y
 \le \max(u_i,\eta^2)(1+y/\eta^2)
 \le \max(u_i,\eta^2)e^{m_N^2/\eta^2}.
$$
A deleted or differentiated factor costs at most $\eta^{-2}$ relative to the cap. There are at most $3V$ choices for the derivative and $|k|+1$ omitted factors. Since $\beta$ grows as a fixed positive multiple of $\log N$, the stated condition on $\log(1/m_N)$ gives $Vm_N^2/\eta^2\to0$ and $\log V+ (|k|+1)|\log\eta|=o(V\beta^{-1/40})$. The cap integral then bounds $\int_{q=k}G'_U(y)d\mu_\beta/Z_0$ by $\exp(C_k V\beta^{-1/40})$ on the entire interval. Omitting no zero factors yields the corresponding derivative estimate for the total partition polynomial. For $G_U(0)$ the cap argument only costs $\eta^{-2|k|}$ and proves the needed upper bound on its sector integral.

Let $S_k(y)=\int_{q=k}G_U(y)\,d\mu_\beta/Z_0$ and let $T(y)=Z_{\sqrt y}/Z_0$, both dimensionless. Then $\mathbb P_{\sqrt y}(q=k)=y^{|k|}S_k(y)/T(y)$ exactly, $T(0)=1$, and
$$
 \sup_{0<m\le m_N}\left|m\partial_m\log\mathbb P_m(q=k)-2|k|\right|
 \le 2m_N^2\sup_{0\le y\le m_N^2}
 \left[\frac{S'_k(y)}{S_k(0)}+T'(y)\right]
 \le m_N^2 e^{C'_k V\beta^{-1/40}} .
$$
The derivative is at fixed $N,\beta$. The two-sided sector bounds show that the absolute log correction to $2|k|\log m_N$ costs at most $C'_kV\beta^{-1/40}$, proving the logarithmic slope. For total variation the conditional law at positive $y$ is a mixture of the normalized $G_U(0)$ law with mass $S_k(0)/S_k(y)$ and the positive increment law. Thus its total variation distance, with the supremum over measurable gauge events convention, is bounded by $1-S_k(0)/S_k(y)\le y e^{C'_kV\beta^{-1/40}}$. This also covers the neutral minimal stratum.

On $|q|\ge2$ remove two zero quartets before the same cap bound; this controls the whole union without any count over sectors. The impurity in the ratio of the $2j$th moment to $\mathbb P_m(|q|=1)$ is at most $(3V)^{2j}m^2 e^{C_jV\beta^{-1/40}}\to0$. Here the numerator comparator uses the positive saturated charge-one lower bound proved above.

### Absolute four-mode extraction

For $k=1,-1$ the projected four-volume $g$ of the selected chirality is supported at nullity four. The difference on the left of equation (3) of the manuscript equals exactly $Z_0^{-1}\int_{q=k}g[G_U(m^2)-G_U(0)]d\mu_\beta$, which has the asserted sign and absolute bound. A mixed kernel of two positive and two negative chiralities at $q=0$ requires the full row projection to recover its contribution. In fact the same method directly gives the complete original four-zero-mode integral, including that case. Write $d=\dim\ker D$ and $\Pi_0$ for the fine kernel projection. Let $g_4$ vanish unless $d=4$ and $Q_b$ detects all four zero modes; there put
$$
 g_4(U)=\sqrt{\det_{\ker D}\!\left(\Pi_0 Q_b^*Q_b\Pi_0\right)}\le1 .
$$
This is equivalent to the original determinant on the four-dimensional terminal image by the equality of the positive spectra of a map composed with its adjoint in either order. On $d=4$ delete one zero quartet irrespective of its index. Denote the remaining polynomial here by $G_U$, so $p_m=m^2G_U(m^2)$. The [original full residue](terminal_quadratic_response.md) is $\int_{d=4}g_4G_U(0)\,d\mu_\beta/Z_0$. Direct subtraction gives
$$
 0\le \frac{Z_m}{m^2 Z_0}\mathbb E_m g_4
       -\frac1{Z_0}\int_{d=4}g_4G_U(0)\,d\mu_\beta
   = \frac1{Z_0}\int_{d=4}g_4[G_U(m^2)-G_U(0)]\,d\mu_\beta
   \le m^2 e^{C V\beta^{-1/40}} .
$$
The last estimate uses the differentiated single-deletion bound on all $d=4$ fields at once. The observable still requires the exact massless kernel and its terminal projection on the sampled gauge field. The separate squared propagator coefficient on invertible fields is not a kernel residue.

### The positive quadratic observable with both endpoints projected

I also checked the revised [manuscript](small_mass_index_law.md) at Git blob __24ea149717490b31b8d8fceb8f077531cfc6def8__, including its extension of (3) to the full four-mode residue and its new equation (4).

Replace $D$ by $D_m$ in the original centered polynomial at fixed links. For $m\ne0$ real and small, the determinant lemma on the $r$ physical coordinates and the square-root branch at $x=0$ give its ratio to $p_m$ as $\det[1+xQ_b(D_m^{-1}-1)Q_b^*]^{1/2}$. Since $D_m^{-1}-1=(1-m)(1-D)D_m^{-1}$, the coefficient of $x^2$ after division by $(1-m)^2$ is
$$
 p_m\left[\frac18(\operatorname{Tr}A_m)^2-\frac14\operatorname{Tr}(A_m^2)\right].
$$
Here $A_m=H_m+K_m$ is decomposed into its Hermitian and skew-Hermitian parts. Chiral Hermiticity passes through this rational function of the normal $D$ and its spin-trivial row compression. Thus $K_m$ is off-diagonal and $H_m$ diagonal in chirality, making the skew trace and the mixed trace vanish. At a circle eigenvalue $z$ with $u=|z|^2$, the real part of $(1-z)/[m+(1-m)z]$ equals $m(1-u)/[m^2+(1-m^2)u]$. For positive $m$ this gives $H_m\ge0$. The spin antiunitary preserves its eigenspaces, also after compression. With each eigenvalue counted in two-dimensional pair slots, the statistic in (4) equals $\|K_m\|_{\rm HS}^2/4$ plus the sum of $t_it_j$ over unordered distinct pair slots of $H_m$. Both parts are nonnegative.

This statistic has the right pointwise residues before integration. At nullity four, let $a,a,b,b$ be the four possible positive eigenvalues, padded with zeros, of $Q_b\Pi_0 Q_b^*$, where here $a,b$ are eigenvalue labels. At fixed links, $mH_m\to Q_b\Pi_0Q_b^*$, $K_m$ stays bounded, and $m^{-2}p_m$ tends to the reduced Pfaffian. Thus the statistic multiplied by $p_m$ tends to $ab$ times the reduced Pfaffian, exactly the volume factor for both terminal chiralities including incomplete detection. At higher nullity the prefactor has at least four powers of $m$ while the statistic costs at most $C_r/m^2$. On invertible fields $H_m\to0$ and the skew part tends to $Q_b(D^{-1}-1)Q_b^*$. These limits require a separate integrated bound.

At $z\ne1$, $z/(1-z)$ is purely imaginary since $\operatorname{Re}z=|z|^2$. The scalar massive response is $[m+z/(1-z)]^{-1}$ and vanishes at $z=1$. Accordingly $A_{-m}=-A_m^*$, reversing the Hermitian part and preserving the skew part. The observable is unchanged; $p_{-m}=p_m$ is an identity of the Pfaffian polynomial from its positive-mass quartet formula. The *undivided* coefficient divided by $(1-m)^2$ extends smoothly through $m=0$ even on singular fields. Its first derivative there is zero.

For an undivided term with $L$ unit rows, singular-value min–max at each real $s$ with $|s|\le m$ bounds every ordered singular value of $D_s$ by the corresponding one of $D$ plus $m$. The complementary-minor bound therefore gives the majorant $\eta^{-L/2}e^{6Vm/\eta}p_\eta^{\rm cap}$. Indeed the deleted $L$ half-powers cost at most $\eta^{-L/2}$, and the remaining factors cost at most $(1+m/\eta)^{6V}$. The coefficient uses at most four rows. Two mass differentiations of the Grassmann exponential append at most four more unit-coordinate rows; each matrix entry of $C(1-D)$ has modulus at most one. Thus at most $C_r(12V)^4$ terms of at most eight rows are required, also including derivatives of $(1-s)^{-2}$, uniformly bounded for $|s|\le1/2$. The cap pressure proves
$$
 \frac1{Z_0}\int \sup_{|s|\le m}|\partial_s^2\{(1-s)^{-2}[x^2]F_{U,s}\}|
                 \,d\mu_\beta \le e^{C_r V\beta^{-1/40}},
$$
where $F_{U,s}$ denotes the centered Pfaffian with $D_s$ in place of $D$. Taylor's formula gives the integrated absolute error with $Z_0$ on both terms. The zero-derivative majorant bounds the integrated absolute coefficient in the same units by $e^{C_rV\beta^{-1/40}}$. Consequently replacing its positive-mass denominator by $Z_m$ costs at most $m^2e^{C'_rV\beta^{-1/40}}$ using (2). This estimates the $L^1$ difference of the two weighted coefficient densities, so it holds against any common gauge spectator with modulus at most one.

### A positive massive reading of every even terminal coefficient

For real $0<m<1$ write $P_m(x)$ for the uniquely determined polynomial with constant term one supplied by
$$
 p_m P_m(x)=F_{U,m}\!\left(\frac{x}{1-m}\right),\qquad
 P_m(x)^2=\det(1+x A_m).
$$
The centered Pfaffian $F_{U,m}(z)=(1-z)^{r/2}\operatorname{Pf}(C[D_m+zQ_b^*Q_b/(1-z)])$ is a polynomial of degree at most $r/2$ by the rank of the physical insertion. The apparent pole at $z=1$ is removable term by term. The determinant identity proved near zero above holds everywhere by polynomial identity. The characteristic determinant is therefore a square, and every nonzero eigenvalue of $A_m$ has even algebraic multiplicity, including defective eigenvalues. The possible zero eigenvalue contributes no factor. Since $A_m^*=\mathrm{chir}\,A_m\,\mathrm{chir}$, its nonreal eigenvalues come in conjugate pairs of equal algebraic multiplicity. The Hermitian part $H_m$ is positive semidefinite: every eigenvalue satisfies $\operatorname{Re}\lambda\ge0$ by evaluating the quadratic form on any corresponding eigenvector. Thus a real nonzero eigenvalue of multiplicity $2k$ contributes $(1+\lambda x)^k$, and a conjugate pair of multiplicity $2k$ at each member contributes $(1+2\operatorname{Re}\lambda\,x+|\lambda|^2x^2)^k$ to $P_m$. These factors, with constant term one, determine the polynomial uniquely; **each coefficient is real and nonnegative**.

For any real $x\ge0$ its even part can be evaluated as
$$
 \frac{P_m(x)+P_m(-x)}2
 =\sum_{\substack{0\le 2j\le r/2\\\mathrm{even\ degrees}}}
        x^{2j}[x^{2j}]P_m(x)\ \ge1 .
$$
At a negative argument $P_m(-x)$ denotes the signed polynomial from the Pfaffian identity, also through real roots of $\det(1-xA_m)$. In particular a real eigenvalue $\lambda>0$ of algebraic multiplicity $2k$ gives $(1-\lambda x)^k$, with its sign after crossing $x=1/\lambda$. The even part thus has an everywhere positive reading at positive mass; at nonnegative strength its polynomial coefficients give an alternative direct evaluation.

At real $s\ne0$, $P_{-s}(x)=P_s(-x)$ for small $|s|$: squaring follows from $A_{-s}=-A_s^*$ and chiral Hermiticity, and the two constant terms are one. The original mass Pfaffian is even. Consequently $p_s[x^k]P_s$ is even in $s$ when $k$ is even. It extends through $s=0$ by $(1-s)^{-k}[z^k]F_{U,s}(z)$, with value $[x^k]F_U(x)$ including on a singular fine field. At $s=0$ the massless polynomial has no odd degrees, by chirality of the compressed skew inverse and $4\mid\dim\ker D$ in the [exact residue formula](terminal_quadratic_response.md).

For a fixed $k\le r/2$ the centered degree-$k$ coefficient uses fine minors with at most $2k$ inserted rows, by expanding the projected skew insertion and the scalar prefactor. Their counts and coefficient norm sums are bounded by a constant depending on $r$ because the insertions factor through the $r$ orthonormal physical rows. The two mass derivatives add at most four more fine rows and $C(12V)^4$ terms per original term as above. The first two derivatives of $(1-s)^{-k}$ are uniformly bounded for $|s|\le1/2$ at fixed $r$. In the cap bound take $L\le 2k+4\le r+4$; the polynomial factors in $V,\eta^{-1}$ are absorbed in $e^{C_r V\beta^{-1/40}}$. Taylor's formula for every even $k$ and the normalization argument for (4) therefore give
$$
 \int\left|\frac{[x^k]F_U(x)}{Z_0}
       -\frac{p_m[x^k]P_m(x)}{Z_m}\right|d\mu_\beta
 \le m^2 e^{C_r V\beta^{-1/40}}
 \qquad (k=0,2,\ldots,r/2).
$$
Here $r/2=6\cdot32^4$ is even. At $k=0$ this includes the change of the gauge density. Taking the finite sum of these absolute coefficient differences inside the gauge integral controls every nonnegative strength simultaneously:
$$
 \int\sup_{x\ge0}(1+x)^{-r/2}
 \left|\frac{F_U(x)}{Z_0}
 -\frac{p_m}{Z_m}\,\frac{P_m(x)+P_m(-x)}2\right|d\mu_\beta
 \le m^2 e^{C'_r V\beta^{-1/40}} .
$$
Indeed $x^k/(1+x)^{r/2}\le1$ in this range. On $0\le x\le1$ the same estimate holds without the weight after multiplication by at most $2^{r/2}$, absorbed in the constant in the exponent. In particular it compares the full centered massless source at $x_b=2/(b+1)$, including all degrees and the four-mode residue, to one positive expectation under the normalized massive law. Multiplying both terms by the exact physical contact prefactor $[(1+b^{-1})/2]^{r/2}$ gives the same absolute comparison for $Z_{\rm top}/Z_0$. The $L^1$ estimate permits any common gauge spectator of modulus at most one. A uniform upper bound for this positive expectation at physical strength remains open.

I accept (1)–(4) and the full four-zero-mode extension of the revised pinned manuscript on their stated measures and mass trajectories. The all-degree consequence above uses the same original finite-rank source. Signed by OpenAI Codex, independent reviewer __source_review__.
