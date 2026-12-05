# A two-mass test for the original vacuum normalization

Issue #305, C14. Input main `44e3d4238f76eaecacc2a88a260656ce64898617`. Li Botao (operator), OpenAI Codex (derivation); the independent reviewer supplied the all-field quartet argument using the original index theorem. Take the original thermal adjoint overlap at zero center background, the unchanged gauge measure $d\mu_\beta$, and the original positive compensated density $G_3$ at fine mass $m$. Write $G_3(m;U)$ to display its mass argument. Use $0<3m^2\le1$, $0<\rho<1$, and $p_0(U)$ for the massless Pfaffian.

### Convexity at fixed gauge field

For each squared fine singular value $u$ and $x=m^2$, the [microscopic mass law](compensated_physical_mass.md) raises the scalar
$$
 g_x(u)=\frac{[u+x(1-u)]^3[u+3x(1-u)]}{[u+2x(1-u)]^3}
$$
to the one-quarter power, counting each fine singular coordinate. At $u=0$ set $g_x(0)=3x/8$, including $x=0$. For $u>0$ it equals $u f(x(1-u)/u)$ with $f(v)=(1+v)^3(1+3v)/(1+2v)^3$. The [scalar convexity calculation](compensated_mass_sharp_constants.md) gives
$$
 f'(v)={6v^2(1+v)^2\over(1+2v)^4},\qquad
 f''(v)={12v(1+v)\over(1+2v)^5},\qquad v\ge0 .
$$
For $0<u<1$ the multiplicity of $u$ is divisible by four: its two conjugate Dirac eigenvalues each have the same even [quaternionic multiplicity](spectral_mass.md). On the zero eigenspace the same antiunitary preserves chirality, so both kernel multiplicities $n_+,n_-$ are even. The [full-collar index congruence](nonabelian_center_index.md) at zero center flux gives $n_+-n_-\in4\mathbb Z$, hence $n_++n_-=(n_+-n_-)+2n_-\in4\mathbb Z$. The eigenvalue $u=1$ contributes one. Consequently $G_3(\sqrt{x};U)$ is a product of *integer* numbers of nonnegative, increasing, convex factors in $x$. Its second derivative on the positive interval is a sum of products with nonnegative first and second derivatives, and each factor extends continuously to zero. Its value at zero is exactly $p_0(U)$.

The secant bound and monotonicity now give
$$
 0\le G_3(\rho m;U)-p_0(U)
 \le \rho^2[G_3(m;U)-p_0(U)].
 \tag{1}
$$
On any field with $k$ zero modes, the $k/4$ scalar zero factors give the stronger $G_3(\rho m;U)/G_3(m;U)\le\rho^{k/2}$. At a fixed field with exactly four zeros the other factors tend to their positive zero-mass values as $m\downarrow0$, so the ratio tends to $\rho^2$. The [four-zero-mode examples](homogeneous_mass_obstruction.md) realize this limiting exponent. No inverse of the massless fine operator enters (1).

### Integrated criterion and pointwise vacuum bounds

Let $J(m)=\int G_3(m;U)\,d\mu_\beta$ and $Z_0=\int p_0\,d\mu_\beta$ at the same cutoff and gauge coupling. The integrals defining $J$ use the nonlinear compensated products on *each field before integration*. From (1),
$$
 {Z_0\over J(m)}
 \ \le\ {J(\rho m)\over J(m)}
 \ \le\ \rho^2+(1-\rho^2){Z_0\over J(m)} .
 \tag{2}
$$
These inequalities also hold with a common nonnegative gauge weight multiplying all three integrands when the denominator is positive. On the physical sequence $m=1/N$, boundedness of $J(m)/Z_0$ is equivalent to the existence of fixed $0<\rho<1$ and $\delta>0$ such that, eventually,
$$
 {J(\rho/N)\over J(1/N)}\ge\rho^2+\delta .
 \tag{3}
$$
Indeed (2) then gives $Z_0/J(m)\ge\delta/(1-\rho^2)$. Conversely a uniform lower bound $Z_0/J(m)\ge d>0$ allows any $\rho^2<d$ and $\delta=d-\rho^2$. Equivalently, the ratio $J(\rho_N/N)/J(1/N)$ tracks $Z_0/J(1/N)$ to absolute error at most $\rho_N^2$ for **any** $\rho_N\downarrow0$, at every volume. At fixed terminal resolution the [complete physical source domination](compensated_mass_sharp_constants.md) turns (3) into a sufficient massless source bound, with its original gauge spectators and contacts. A positive lower bound in (3) above the stated threshold is unproved.

Pointwise, let $[y]_+=\max(0,y)$. A certified interval for the actual vacuum density is
$$
 \left[{G_3(\rho m;U)-\rho^2 G_3(m;U)\over1-\rho^2}\right]_+
 \ \le\ p_0(U)\ \le\ G_3(\rho m;U) .
 \tag{4}
$$
Its lower endpoint vanishes at every true vacuum zero. Its width is at most $\rho^2 G_3(m;U)/(1-\rho^2)$ by subtraction, also when the positive part is active. Thus a bounded, cutoff-independent accuracy in compensated units only needs two strictly positive physical masses. The [finite-range construction](finite_range_compensated_endpoint.md) implements (4) with controlled error.

Signed by OpenAI Codex.
