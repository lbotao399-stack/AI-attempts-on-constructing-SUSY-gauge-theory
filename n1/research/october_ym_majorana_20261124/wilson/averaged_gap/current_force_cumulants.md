# Connected moments of the temporal gauge force at the physical Ward cut

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator, OpenAI Codex, calculation from `af4e5e767a3503e27326bf364e36b9318147061a`. Use the original complete two-plane current at separation $u=N/3,N/3\pm1$, either temporal spin, and the two mass regimes and slab placements of the [physical force insertion](physical_cut_temporal_force.md). Keep $\beta=4\log N/K$ with fixed $K>0$. For any unit color direction, let $\kappa_{2k}$ be the order-$2k$ cumulant of that component of $\nabla_e S/\sqrt\beta$ in any single nonzero source direction, divided by its original Gram before taking the cumulant. Equivalently, these are the derivatives at zero of the logarithm of its normalized moment-generating function. The signed integral defines all these derivatives. Then for every fixed $k\ge1$,
$$
 \kappa_{2k}=6(2k)!\binom{1/2}{k}\,\beta^{1-k}+O_k(\beta^{-k}).
 \tag{1}
$$
Odd cumulants vanish. In particular the second, fourth and sixth are $6+O(\beta^{-1})$, $-18/\beta+O(\beta^{-2})$ and $270/\beta^2+O(\beta^{-3})$. The bounds are uniform over the source directions and both physical slab orders.

**Uniform disk after removing the scalar Wilson factor.** Write $C(\theta)$ for the Fourier matrix of the force, with $G_\sigma(u)^{-1/2}$ on both ends, and $I$ for the identity on its source plane. By gauge invariance it depends only on $|\theta|^2$. Set $\tau=|\theta|^2/\beta$ and $z=\sqrt{1-\tau}$ on the branch through one. The [exact Gauss integral](../signed_window/temporal_gauge_force_characteristic.md) gives
$$
 C(\theta)=e^{6\beta(z-1)}H(\tau),\qquad H(0)=I .
 \tag{2}
$$
Here $H$ is the same normalized current with the electric multiplier
$$
 \sum_{j=0,1,2\;\mathrm{matter\ spins}}a_j(\sqrt\tau)P_j
 \prod_{P\;\mathrm{six\ incident\ faces}}
 \frac{\lambda_{d_P}(z\beta)}{\lambda_{d_P}(\beta)}.
$$
The character factor $a_j$ and the local color-spin projector $P_j$ use the conventions of that integral. Each $a_j(\sqrt\tau)$ is analytic near zero because the finite character is even. On $|\tau|\le1/8$ one has $|z-1|=|\tau|/|1+z|\le1/8$. The [complex plaquette estimate](current_temporal_price_moments.md) gives each complex ratio a positive diagonal majorant; the mean of their product is bounded in either centered column, uniformly on this disk. The three $P_j$ are orthogonal projections commuting with these majorants. In the mixed pairing apply Cauchy–Schwarz in the majorant to both original neighboring columns and use their bounded unit-lag normalization. Hence $\|H(\tau)\|\le C$ there. Analyticity follows also from the entire finite-volume radial characteristic and (2). Cauchy's formula gives $\|H(\tau)-I\|\le C'|\tau|$ on the half disk.

For a unit vector $v$ in the Gram-normalized plane, the analytic logarithm of $v^*H(\tau)v$ through zero is uniformly bounded on a smaller fixed disk. In the moment-generating function replace $|\theta|^2$ by $-r^2$, where $r$ is a real scalar. The logarithm of (2) then equals
$$
 6\beta\big(\sqrt{1+r^2/\beta}-1\big)+
            \log\big(v^*H(-r^2/\beta)v\big).
$$
Its coefficient of $r^{2k}$ gives (1) by Cauchy's estimate. The same disk controls every fixed order, with constants allowed to depend on that order.

**First correction to the full density.** Let $\gamma(x)=e^{-|x|^2/12}/(12\pi)^{3/2}$ be the three-component Gaussian density. Let $A=H'(0)$ and let $\Delta$ act on the three measured color coordinates. The coefficient is determined by the actual squared-force insertion at that cutoff,
$$
 A=\frac{\beta}{6}\left[18I-
 G_\sigma(u)^{-1/2}G_{\sigma,|\nabla_e S|^2/\beta}(u)G_\sigma(u)^{-1/2}\right].
 \tag{3}
$$
Indeed the coefficient of $|\theta|^2$ in the radial characteristic is minus one sixth of this normalized squared moment. On $0<K<16/9$, in particular $K=1$, the unsmoothed normalized matrix density differs from
$$
 \gamma I-\frac{1}{\beta}\left[A\,\Delta\gamma+
                    \frac34(\Delta^2\gamma)I\right]
 \tag{4}
$$
by $O(\beta^{-2})$ in integrated operator norm. This formula retains the original finite-cutoff matter contribution in $A$.

To check the error, put $s=|\theta|^2$. For $0\le s\le c\beta$ with small fixed $c>0$, expand $H(s/\beta)=I+A s/\beta+O(s^2/\beta^2)$. The scalar exponent is $-3s-3s^2/(4\beta)+O(s^3/\beta^2)$, with both corrections nonpositive for real $s$. Taylor's integral remainder for the exponential gives
$$
 C(\theta)= e^{-3s}\left[I+(A s-3s^2I/4)/\beta\right]
              +O\!\left(\beta^{-2}(1+s)^4 e^{-3s}\right).
$$
For derivatives up to order two, the same bound holds with a larger fixed polynomial and $e^{-2s}$. In detail, $6\beta(1-\sqrt{1-s/\beta})-3s=s^2 b(s/\beta)/\beta$, where $b$ is analytic, $b(0)=3/4$, and $b\ge3/4$ on the real interval. Use $e^{-x}=1-x+x^2\int_0^1(1-v)e^{-vx}\,dv$ with $x=s^2 b(s/\beta)/\beta$. Differentiation under this integral preserves a polynomial bound and the explicit remainder factor $\beta^{-2}$. All derivatives of $H$ and $b$ used here are uniformly bounded on the smaller disk. Take a smooth cutoff equal to one at $|\theta|\le\sqrt\beta/2$ and zero at $|\theta|\ge 3\sqrt\beta/5$. Above the smaller Taylor interval, the unprojected low part and two derivatives are exponentially small on its support by the fixed real-stiffness derivative estimates in the [physical force proof](physical_cut_temporal_force.md) (take its fixed Fourier radius strictly above $3/5$). For the complementary cutoff use the [six-bond projection and high-frequency bounds](physical_force_fourier_tail.md). Its discarded signed measure has variation smaller than every inverse power of $\beta$ before filtering. Applying identity minus the low filter costs at most one plus the $L^1$ norm of the inverse transform of the fixed smooth cutoff, independently of its dilation. The projected annulus and high-frequency bounds for the first two derivatives are exponentially small for $K<16/9$. Plancherel with the first two Fourier derivatives and Cauchy–Schwarz against $(1+|x|^2)^{-1}$ give the integrated bound in (4).

**The Gaussian error has order exactly $1/\beta$.** For the normalized scalar readout in any unit source direction, write $C(s)$ for its characteristic at squared radius $s$. The single bounded test formed from the two cosine frequencies at $s=1/3,2/3$ obeys
$$
 e^2 C(2/3)-2e C(1/3)+1=-\frac{1}{6\beta}+O(\beta^{-2}).
$$
The same expression is zero for $\gamma$. The first-order coefficient from $A$ cancels. Thus the supremum of the absolute difference over measurable tests of modulus at most one is at least $[1/(6\beta)-O(\beta^{-2})]/(e^2+2e)$ at every fixed $K>0$; the constant term in the test cancels because both integrals have mass one. At $K=1$ the [matching upper bound](physical_force_fourier_tail.md) applies. These coefficients refer to a central slab observable in the two-source current. The sign of the integrated Ward fitting numerator still depends on the electric and magnetic terms at the two source insertions.

[Independent correction and moment review](physical_force_correction_review.md) · [Explicit mass dependence of the density coefficient](current_slice_gluino_review.md) · [Joint analytic remainder](current_kinetic_gluino.md)
