# The normalized vacuum observable of the reduced chiral Dirac operator

Issue #305, C14, zero-center thermal adjoint overlap. Input main `44e3d4238f76eaecacc2a88a260656ce64898617`. Li Botao (operator), OpenAI Codex (derivation). Let $D$ be the fine half overlap and $S$ its [exact chiral Schur complement](local_retained_schur.md) on the [block-local retained space](block_local_soft_space.md). Use $m=1/N$, $x=m^2$, and $N=32\cdot3^j$. For either operator $K=D,S$ write $R_K$ for its positive massless Pfaffian divided by its compensated three-mass Pfaffian. On $S$ use its *own homogeneous* masses $s+(1-s)S$ at $s=m,\sqrt2 m,\sqrt3m$. The [physical fine mass law](spectral_mass.md) applies on the retained space because $S$ obeys the same normalized chiral identity, reality, and charge-transpose relation, with the [intrinsic Pfaffian orientation](local_retained_schur.md). Thus at fixed field
$$
 R_K=\prod_{\sigma_i(K)\ {\rm singular\ coordinates}}
 \left[{u_i\over g_x(u_i)}\right]^{1/4},\qquad u_i=\sigma_i(K)^2 ,
$$
where $g_x$ is the positive scalar in the [mass endpoint calculation](compensated_massless_endpoint.md). A zero factor makes the full ratio zero. Otherwise write $\ell(u)=\log[g_x(u)/u]$. Every ratio belongs to $[0,1]$.

### Controlling the product for arbitrary multiplicities

In increasing order, $\sigma_i(D)\le\sigma_i(S)$ for every retained index, including above the well-approximated band. Indeed for $\epsilon>0$ the inverse of the Schur matrix of $D+\epsilon$ is the orthogonal compression of its inverse. Singular min–max in decreasing order and reciprocation give the inequality. Letting $\epsilon\downarrow0$ is valid since the discarded compression stays strictly accretive. Since $u/g_x(u)$ increases with $u$, and omitted fine factors are at most one, $R_D\le R_S$.

Take $t=1/\beta$, with $\beta/\log N$ in a fixed compact positive interval. For all $\sigma_i(D)\le t$ the [low-band estimate](block_local_soft_space.md) gives
$$
 u_i\le \sigma_i(S)^2\le {u_i\over(1-2\eta)^2},
 \qquad \eta=C(t^2+L^{-2})\sqrt\beta\le C'\beta^{-3/2} .
$$
All these retained values are eventually below $1/2$. For $0<u\le1/2$ write $v=x(1-u)/u$ and $\ell(u)=\log f(v)$ with $f(v)=(1+v)^3(1+3v)/(1+2v)^3$. Its log derivative is $6v^2/[(1+v)(1+2v)(1+3v)]$. Dividing this derivative by $v^2$ gives a decreasing function. Integrating from zero to $v$ therefore yields $v(\log f)'(v)\le3\log f(v)$. It follows that
$$
 0\le-{d\log\ell(u)\over d\log u}
 ={v(\log f)'(v)\over (1-u)\log f(v)}\le6.
$$
Hence $\ell(\sigma_i(S)^2)\ge\gamma\,\ell(u_i)$ in the positive low band with $\gamma=(1-2\eta)^{12}$. Above $t$, $\log f(v)\le2v^3$ by direct integration of the same derivative. The fine contribution of that entire band to $-\log R_D$ is at most $H_{\rm tail}=6\beta^6/N^2$ since the fine dimension is $12N^4$. The retained contribution above the paired low indices is nonnegative. These inequalities prove on **every admitted field**
$$
 R_D\ \le\ R_S\ \le\ \exp(\gamma H_{\rm tail}) R_D^\gamma .
 \tag{1}
$$
At a fine zero the explicit kernel isomorphism gives $R_D=R_S=0$, including fields of nonzero index. Formula (1) never accumulates the individual relative errors by multiplying one constant for every low mode.

### The original gauge expectation

Integrate against the probability with density $G_3(m;U)$ times the original gauge weight, divided by $J(m)=\int G_3(m;U)\,d\mu_\beta$. Call this expectation $\mathbb E_m$. Its massless fraction is $\mathbb E_m R_D=Z_0/J(m)$. Concavity of $y^\gamma$ on $[0,1]$ gives
$$
 {Z_0\over J(m)}
 \le\mathbb E_m R_S
 \le e^{\gamma H_{\rm tail}}\left({Z_0\over J(m)}\right)^\gamma .
 \tag{2}
$$
In particular a cutoff-independent positive lower bound for $\mathbb E_m R_S$ is necessary and sufficient for boundedness of $J(m)/Z_0$. To see the uniform absolute accuracy even as $Z_0/J(m)$ tends to zero, note that $y^\gamma-y\le (1-\gamma)/(e\gamma)$ by integrating $-y^s\log y$ over $\gamma\le s\le1$. Equations (1) and (2) give an absolute error bounded by $C(\beta^{-3/2}+\beta^6/N^2)$. For any bounded gauge spectator the same absolute error holds in compensated units by the pointwise inequality. On an independently chosen family of positive gauge weights the fieldwise theorem still holds; (2) uses the original compensated probability.

For the law in (2), the [finite-range positive approximation](finite_range_compensated_endpoint.md) to the density at $m$ has multiplicative error $e^{\pm N^{-p}}$ for any fixed $p>0$. Normalizing it changes the expectation of every $[0,1]$-valued observable by at most $e^{2N^{-p}}-1$. Thus the positive test in (2) can use the gauge law with those finite-range coefficients and the massless fraction of the *actual chiral* retained operator. The original unamputated source and vacuum still have the exact oriented common hard factor. The estimate for $R_S$ alone does not bound its expectation from below.

Signed by OpenAI Codex.
