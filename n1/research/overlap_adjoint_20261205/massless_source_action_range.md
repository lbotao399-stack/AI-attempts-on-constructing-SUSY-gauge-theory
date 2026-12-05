# An action range carrying the normalized massless sources

Issue #305, C14. Li Botao (operator), OpenAI Codex (derivation). Let $V=N^4$, $N=32b$, $b=3^j$, and use the actual common coupling $\beta=4\log N/K_0$. Write $S_W/4$ for the sum of the $6V$ fundamental plaquette deficits $(2-\operatorname{Tr}U_p)/2$. The following exclusions are absolute estimates after division by the original massless vacuum $Z_0$. Each includes the full gauge integral and all zero-mode-saturated source components.

### Both tails of the mean plaquette action

For any original terminal word $I_k(U)$ of degree $k$ with unit-norm or smaller rows, including its blocking contacts, the [complementary-minor estimate](ordered_source_minors.md) gives $|I_k(U)|\le(1+1/\sqrt2)^k$, since every singular value and $1/b$ are at most one. Additional gauge spectators of supremum norm one are permitted. For all sufficiently large $N$ there are absolute constants $0<L<U<\infty$ such that
$$
 \frac1{Z_0(\beta)}\int_{\beta S_W/(4V)\,\notin[L,U]}
         dU_{\rm links}\,\prod_p W_\beta(U_p)\, |I_k(U)|
       \le 2(1+1/\sqrt2)^k e^{-2V}.                                    \tag{1}
$$
In particular every fixed-degree normalized physical reading can be restricted to this same action range with the displayed error.

Here are explicit constants. Put
$$
 A=180\log2+4\log(192\cdot2^{66})
     +6\log(24\cdot960^3e^{8/3})+48+3\log12+6,\quad
 T=2e^{(A+4)/3},\quad L=1/(T-1),\quad U=2(A+\tfrac92\log2+2).
$$
Let $d=3V+1$ be the number of non-tree links and let $q=3(V-N^3)$ count the independent temporal faces used in [the pressure bounds](massless_vacuum_pressure.md). For clarity use a hat for removal of the shared scalar $e^{6\beta V}$. Denote by $\widehat Z_{\rm gauge}$ the integral of the original collars and shifted Wilson factors alone. The upper-bound argument of (1) in that note applies to this integral. Its lower-bound argument for $\widehat Z_0$ at $\rho=2^{-22}/\sqrt{1+\beta}$ therefore gives, for $a>0$,
$$
 \frac{\widehat Z_{\rm gauge}(a\beta)}{\widehat Z_0(\beta)}
 \le e^{AV}\left(\frac{1+\beta}{1+a\beta}\right)^{3q/2}.               \tag{2}
$$
Indeed $d\le4V$, $q\le3V$, $\beta\rho^2\le1$, and the leftover power $(1+\beta)^{3(d-q)/2}$ is at most $e^{6V}$ once $\log(1+\beta)\le N$. This last condition and $\beta\ge1$ both hold eventually on the Ward family.

For $\beta S_W/(4V)>U$, split the shifted Boltzmann factor at $a=1/2$. The event contributes at most $e^{-UV/2}$ times (2) and the word bound. The ratio in parentheses in (2) is at most two, giving $e^{-2V}$. For $\beta S_W/(4V)<L$, compare to $a=T$. The event costs at most $e^{(T-1)LV}=e^V$, while $(1+\beta)/(1+T\beta)\le2/T$. Since $3q/2\ge3V$, (2) is at most $e^{-4V}$. Addition gives (1). Neither bound divides by the vacuum density of a particular link field.

### Sharp probability of uniformly bounded physical curvature

Let $M>0$ be fixed and $e$ be the largest adjoint plaquette chord. For the positive vacuum gauge probability and the separately normalized gauge probability weighted by the full terminal top word, the exact logarithmic rate is
$$
 \lim_{N\to\infty}
 \frac{\log\mathbb P\{e\le M/N^2\}}{V\log N}=-18.                     \tag{3}
$$
The same rate holds for the top-word integral on this event divided by the original vacuum.

For the upper bound, the [successive temporal-face Haar integration](smooth_history_probability.md) gives volume at most $(M/N^2)^{9(V-N^3)}$. Both undivided shifted densities are at most one. The pressure lower bound for either denominator costs at most $C V+(3d/2)\log(1+\beta)$ in its negative logarithm, with a fixed constant $C$, since $r\le12V$ for terminal rank $r$. This contributes zero after division by $V\log N$.

For the lower bound, restrict the tree-gauge logarithms to the balls of radius $\rho=M/(8N^2)$, eventually below $2^{-22}$. Each fundamental plaquette chord is then at most $4\rho$, and its adjoint chord is at most $8\rho$. The restricted vacuum mass in (1) of the [pressure proof](massless_vacuum_pressure.md) is available on precisely this set. For the top word multiply that lower bound by $2^{-r/2}$ using the pointwise terminal Pfaffian identity. Each possible shifted denominator is at most one. The logarithm of $\rho^{3d}$ divided by $V\log N$ tends to $-18$, and the remaining factors, including $48\beta V\rho^2$, contribute zero at this scale. This proves (3).

The unresolved C14 integral now lies in the action range of (1). Equation (3) quantifies the loss from imposing smooth physical curvature on all plaquettes. Neither estimate bounds how many small Dirac singular values or which zero-mode profiles occur inside the action range.
