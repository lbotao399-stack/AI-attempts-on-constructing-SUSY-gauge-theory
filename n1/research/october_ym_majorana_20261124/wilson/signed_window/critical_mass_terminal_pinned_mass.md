# The actual terminal Wilson pin at the pole coefficient for almost every fixed second-order displacement

Let $M\ge2$ be a fixed terminal side, $N=M3^j$, $V=N^4$, $\beta=4\log N/K$ at fixed $K>0$, and let $b_{\rm pole}$ be the original one-loop Wilson mass coefficient. Prescribe **any sequence** of actual terminal gauge fields $V_{\rm term,N}$ before choosing the real constant $c$. At the same sea and valence mass
$$
                m_N=-b_{\rm pole}/\beta+c/\beta^2
$$
use the original terminal gluino pin $p=2/(3^j-1)$, with all common blocking normalization factors removed. Denote its signed scalar at that field by $Z_{m_N,p}(V_{\rm term,N})$ and the original thermal vacuum by $Z_{m_N}$. For Lebesgue-almost every fixed $c$, at all sufficiently large $j$,
$$
 \left|\log \frac{|Z_{m_N,p}(V_{\rm term,N})|}{Z_{m_N}}\right|
       \le C V\beta^{-3/2}(1+\log\beta)^3 .                            \tag{1}
$$
In particular the signed scalar is nonzero. The operator norm of all the terminally conditioned canonical source coefficients at radius $14/25$, now normalized by this **same** prescribed-field, pinned scalar, has logarithm between zero and the right side of (1). Every additional physical row has the multiplicative cost $C\sqrt\beta\|v\|_2$ in the upper estimate; all original degrees are admitted. Both (1) and the source upper logarithm are $o(V/\beta)$. The exceptional null set may depend on the prescribed sequence. Equivalently for almost every $c$ and almost every fixed terminal field under product Haar the bounds hold eventually. This quantifier does not give a uniform bound over fields or a signed Ward zero at a specified value of $c$.

**Mass continuation with the true pin.** Write $z=x+iy$ for the complex bare mass, with $|z|\le R/\beta$ on any fixed disk in the variable $\xi=\beta z$. At each history use the time-local positive comparison of [the canonical spatial theorem](critical_mass_canonical_spatial_pressure.md) at real part $x$, with $u=(R+1)/\beta$ there and a fixed $\epsilon$ for $h=14/25$. Add the true $pP_j$, $P_j=Q_{(j)}^*Q_{(j)}$, to both matrices. Denote the lifted real Dirac matrix by $D$. It has real part bounded below by $c(W+\beta^{-1}I)$, where $W$ is the covariant half-Laplacian. Its trace of the inverse is real by $\gamma_5$-Hermiticity: both lifts are spin scalar and Hermitian. Adding $iyI$ preserves the real part and preserves skew symmetry after multiplication by charge conjugation. The same bordered contraction therefore bounds the original complex-mass vacuum in modulus by $|\det(D+iyI)|^{1/2}$. For the Hilbert–Schmidt norm,
$$
 \log\frac{|\det(D+iyI)|^{1/2}}{|\det D|^{1/2}}
       \le \frac{y^2}{4}\|D^{-1}\|_{\rm HS}^2
       \le C_R V y^2(1+\log\beta).
$$
The first bound follows from $\log\det X\le\operatorname{Tr}(X-I)$ for $X=(I+iyD^{-1})^*(I+iyD^{-1})$ and the reality of the trace. By the variational principle, the $k$th increasing singular value of $D$ bounds below the $k$th increasing eigenvalue of $\operatorname{Re}D$: use $\|Dv\|\ge\langle v,\operatorname{Re}D v\rangle$ on unit vectors in the corresponding large-eigenvalue subspace. Hence the squared Hilbert–Schmidt norm of the inverse is bounded by $C\operatorname{Tr}(W+\beta^{-1})^{-2}$. The heat integral with an extra factor of heat time bounds this trace by $C[V(1+\log\beta)+\beta^2]$ using scalar domination, which proves the second inequality.

At each terminal field the positive real lift, including its finite-rank pin, costs $\exp[C_R V/\beta^{5/2}+8\beta M^4](1+C_R\beta p)^{6M^4}$ relative to the original signed thermal partition $Z_x$ by the same spatial theorem. Let $A$ denote the free scalar tangent in the [anchored signed pressure](critical_mass_anchored_normalization.md). Uniformly on $|x|\le R/\beta$ that theorem gives
$$
       |\log(Z_x/Z_0)-A V x|
             \le C_R V\beta^{-3/2}(1+\log\beta)^2 .
$$
The entire function $F(\xi)=Z_{\xi/\beta,p}(V_{\rm term,N})e^{-A V\xi/\beta}/Z_0$ consequently has $\log|F|\le B_N=C_R V\beta^{-3/2}(1+\log\beta)^2$ on the disk, uniformly in the terminal field. The original Dirac mass enters the undivided finite Grassmann integral polynomially. No complex-mass signed probability is used.

At zero mass the oriented Pfaffian is nonnegative. On every invertible history its inverse has nonnegative real part; the determinant lemma shows the added nonnegative spin-scalar pin cannot lower its positive Pfaffian. The same inequality holds at singular histories by continuity from positive real mass. At the prescribed terminal field the last normalized gauge kernel is at least $e^{-8\beta M^4}$, and the earlier transitions integrate to one. Thus $F(0)\ge e^{-8\beta M^4}$, uniformly.

**Real exceptional set.** Fix $C_0>0$ and $|c|\le C_0$. Use a disk large enough to contain a fixed neighborhood of $[-b_{\rm pole}-1,1]$. The [Jensen and Blaschke estimate](critical_mass_ward_gram_lower.md) bounds the number of zeros on an intermediate disk by $C B_N$ and gives
$$
   \big|\{\xi\in[-b_{\rm pole}-1,1]:\log|F(\xi)|<-C B_N v\}\big|
         \le C e^{-v},\qquad v\ge1 .
$$
Here the absolute value on sets denotes Lebesgue length. The constants are uniform in the pin and field under the disk bounds just proved. Explicitly remove the disk zeros by Blaschke factors; Harnack bounds the logarithm of the zero-free part from below. Each remaining zero $a$ contributes at most $\log^+(C/|\xi-a|)$ to the loss. The exponential of the sum divided by twice the number of zeros has bounded real integral by Hölder and integrability of $|\xi-a|^{-1/2}$. These statements also cover a disk with no zero.

At $\xi=-b_{\rm pole}+c/\beta$ the Jacobian for real $c$ costs $\beta$. Choose $v=4\log(2+\beta)$. The exceptional lengths in $c$ are $O(\beta^{-3})$, summable because $N=M3^j$. Borel–Cantelli and then a countable exhaustion in $C_0$ give the assertion for any one prescribed sequence. Integrating the same exceptional estimate over a fixed terminal field with its normalized Haar measure proves the joint statement by Fubini. Restoring the true $Z_{m_N}$ costs at most the real anchored error. The mixed canonical upper before division is the real spatial estimate at this same pin. The unit insertion gives the lower bound one after division by the same signed scalar, whatever its sign.
