# A uniform local Wilson inverse bound and the derivative of the original Pfaffian

OpenAI Codex for Li Botao. Use the [signed physical interval](sign.md) on the cubic $N^4$ thermal torus. Write $V=N^4$, $H_0=(D_W(0)+D_W(0)^\dagger)/2$, $d_0=d_0(\beta)$ and $\varepsilon=V2^{-2L^4}$ as there. Assume $N\ge2L$, $\varepsilon<1/2$, $Vd_0\ge1$, and $-d_0/2\le m\le1/2592$. These assumptions hold at large $N$ on $g^2=K/\log N$ with fixed $K>0$ in this mass interval.

## Local resolvent on the good event

Let $H_{\rm sc}$ be the ordinary periodic scalar lattice Laplacian with symbol $\sum_{\mu\;{\rm axes}}(1-\cos k_\mu)$, in the normalization of $H_0$. The time sign and all adjoint parallel transports in $4I-H_0$ have norm one. Expanding the positive-time heat semigroup into nearest-neighbor walks gives, on each spin-color block,
$$
 \|(e^{-tH_0})(x,y)\|\le (e^{-tH_{\rm sc}})(x,y),\qquad t\ge0.
$$
The right side has periodic scalar boundary conditions even in time. Integrating against $e^{-td_0}$ bounds the diagonal block of $(H_0+d_0)^{-1}$ at any site by
$$
 \frac{1}{Vd_0}+\frac1V\sum_{\substack{k\ne0\\{\rm periodic\ momenta}}}
 \frac{1}{\sum_{\mu\;{\rm axes}}(1-\cos k_\mu)}\le C+\frac{1}{Vd_0}.
$$
For the last inequality group integer momenta in the centered Brillouin zone by their largest absolute coordinate $j$. At most $Cj^3$ have this radius, and the denominator is at least $8j^2/N^2$. The sum of $j$ up to $N/2$ is at most $CN^2$.

On $H_0>d_0 I$, put $H=H_0+mI\ge(H_0+d_0 I)/4$. The matrix $H^{-1/2}D_W(m)H^{-1/2}$ has Hermitian part $I$, so its inverse has norm at most one. Cauchy–Schwarz in this factorization bounds
$$
 \left|u^*D_W(m)^{-1}v\right|
 \le (u^*H^{-1}u)^{1/2}(v^*H^{-1}v)^{1/2}\le C
 \tag{1}
$$
for any unit spin-color vectors $u,v$, each supported at a single site, including different sites. The fixed $C^{-1}$ charge factor of the actual covariance rotates only a local spin row and costs one. The last $C$ in (1) is numerical under $Vd_0\ge1$.

## Exact local minors at all backgrounds

Take the absolute value of any one fixed two-row complementary minor on these unit rows as its own positive weight. The [one-edge polynomial and box proof](sign.md) controls the probability of $H_0\le d_0 I$ by $\varepsilon$ under this weight too: in the interpolation and cap estimates every fixed tensor evaluation obeys the same degree-24 restriction and the absolute value obeys the same triangle inequality as the comass. The subsequent scalar Neumann box argument is independent of the weight. If its integral vanishes there is nothing to estimate. Otherwise at least $1-\varepsilon$ of this very minor's integral lies in the good set, where (1) bounds it by $C|P_m|$. Thus its absolute integral divided by the full absolute vacuum integral is at most $C/(1-\varepsilon)$, including any exact kernels of $D_W(m)$ in the original ensemble.

For a left or right unit generator $X_{e,i}$ acting on any link, $X_{e,i}P_m$ is a fixed numerical sum of such two-row complementary minors times bounded hopping-derivative entries, supported on the two endpoints and their spin-color coordinates. This follows by polynomial differentiation of the actual Pfaffian; the number of terms is independent of $N$ and the temporal spin sign has magnitude one. It follows that, uniformly in the marked link and its orientation,
$$
 \frac{\int e^{-S_W/g^2}|X_{e,i}P_m|\,dH}{Z_{\rm abs}(m)}
                              \le\frac{C}{1-\varepsilon}.           \tag{2}
$$
The signed denominator costs the additional factor $(1-2\varepsilon)^{-1}$ at negative mass; at nonnegative mass the original vacuum equals its absolute vacuum. Equation (2) controls a local derivative in the integrated physical measure through the logarithmic gauge-running regime.
