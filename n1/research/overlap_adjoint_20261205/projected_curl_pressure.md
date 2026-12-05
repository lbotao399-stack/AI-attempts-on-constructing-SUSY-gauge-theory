# An improved upper bound on the unrestricted physical source ratio

Issue #305, C14/C18. Input main __5e0e6f2e3e51f0a328380e0d702810aa45a249cb__. Li Botao, operator. OpenAI Codex, calculation. Let $Z_T,Z_0,Z_1$ be respectively the complete terminal top integral, the original massless vacuum, and the pure gauge integral on $N=32b$, $V=N^4$, $\beta=4\log N/K_0$. Keep all collars and the original thermal gluino. With $p(1)$ the identity-link thermal Pfaffian, for all sufficiently large $N$
$$
 \log {p(1)Z_1\over Z_0}
 \le C V\,{(1+\log\beta)^{11/10}\over\beta^{1/10}},\qquad
 2^{-r/2}\le {Z_T\over Z_0}
 \le \exp\!\left(C_r V\,{(1+\log\beta)^{11/10}\over\beta^{1/10}}\right).
 \tag{1}
$$
The upper bound acts on the **whole** massless gauge integral, including every zero-mode-saturated sector. The [earlier relative-pressure theorem](massless_relative_pressure.md) had $CV\beta^{-1/40}$ in the upper logarithm. The bound in (1) still grows with the cutoff.

### Tree curl in a single open box

Use boxes with side lengths between $L$ and $2L$, as in [the open-box comparison](open_box_pressure.md), where now $L$ is the integer part of $\varepsilon[\beta/(1+\log\beta)]^{1/10}$. The constant $\varepsilon>0$ will be chosen small and fixed. Below constants do not depend on box shape within these bounds. Use the increasing-coordinate tree gauge and the original three orthonormal log coordinates of a fundamental link. Tree logs vanish. Write $X$ for the other internal logs, $B$ for their ordinary oriented face curl, and $G_\beta$ for the Lebesgue Gaussian integral with density $J_0$ per link and exponent $-\beta\|BX\|^2/2$. All vector norms in the Gaussian calculation are counting Euclidean norms. The original extensive gauge scalar is divided out in numerator and denominator.

There is a real matrix $T$ expressing $X=T BX$. To get its row for a link in direction $i$, move its extra step past the later coordinate segments of the root path, inserting the signed elementary face at each interchange. This uses at most $6L$ faces with no repetition. At every interchange the coordinate in direction $i$ of the lower face corner equals that of the original link base: the extra positive $i$-step is the only one being moved. A given $ij$ face, $i<j$, can therefore occur only in rows for direction $i$ with that prescribed coordinate. There are at most $(2L)^3$ such bases. Each of the three color coordinates uses the same scalar tree matrix. The row and column sums give $\|T\|\le CL^2$; each row has squared norm at most $CL$. The Moore–Penrose left inverse $B^+$ equals $T$ followed on its input by orthogonal projection onto $\operatorname{ran}B$. Hence
$$
 \|B^+\|\le CL^2,\qquad \|B^+\|_{\rm HS}^2\le CL^5,\qquad
 \operatorname{Var}_{G_\beta}(X_e^i)\le CL/\beta .
 \tag{2}
$$
In the variance bound the superscript is any of the three real link coordinates. It follows from the squared row norm of $B^+$ divided by $\beta$.

### Upper gauge integral by a change of curl coordinates

Choose a fixed sufficiently large $\lambda$ and let $\delta=\lambda L^2\sqrt{(1+\log\beta)/\beta}$. In an open box the part with any internal fundamental face chord exceeding $\delta$ costs at most $\exp(-\beta\delta^2/2)$ in shifted Haar units. On the other hand $G_\beta\ge\exp[-CL^4(1+\log\beta)]$ by the product of off-tree log balls of radius $\beta^{-1/2}$. Thus the omitted part costs at most $G_\beta\exp[-L^4(1+\log\beta)]$ on choosing $\lambda$ first. The same root-path interchanges in the group put every remaining link log within $d=C_0 L\delta$ of zero on this event. The remaining integral has original chart density at most $J_0$ per link and collars at most one in shifted units.

For all independent links in the convex product of log balls of radius $2d$, define $\Phi(X)$ to be the concatenated principal Lie logarithms of the internal plaquette products. At large $N$ all these logs exist on the entire product. $\Phi'(0)=B$. Smoothness of the four-link map on a fixed small chart gives block derivative errors at most $Cd$, each supported on its four incident links. Each link occurs in at most six faces. Thus $\|\Phi'-B\|\le Cd$ and $\|\Phi'-B\|_{\rm HS}\le CL^2d$. Set $Y=B^+\Phi(X)$. By (2)
$$
 \|Y'-1\|\le CL^2d\le C'\lambda\varepsilon^5,\qquad
 \|Y'-1\|_1\le \|B^+\|_{\rm HS}\|\Phi'-B\|_{\rm HS}\le C L^{9/2}d .
$$
The subscript $1$ denotes trace norm. Choose $\varepsilon$ after $\lambda$ so that the first bound is at most $1/2$. Integrating the derivative along a segment proves injectivity on the convex domain. The log of the absolute Jacobian is bounded in magnitude by twice the trace norm of $Y'-1$, by the trace-log series. On the good event the chord-square is bounded below by $(1-C\delta^2)$ times the squared face log, using $2\sin(|\Phi_f|/2)$ for the chord. Finally $\|BY\|=\|\operatorname{proj}_{\operatorname{ran}B}\Phi\|\le\|\Phi\|$. After changing variables and extending the $Y$ integral to its whole Euclidean space, the good integral is bounded above by
$$
 \exp(C L^{9/2}d)\,G_{\beta(1-C\delta^2)}
 \le G_\beta \exp[C L^4(d\sqrt L+\delta^2)] .
$$
Summing the box logarithms after dropping crossing weights gives $\log Z_1\le\sum_{\rm boxes}\log G_\beta+CV/L$ in shifted units: $dL^2$ stays bounded, $\delta^2\le C/L^6$, and the omitted-box relative errors are exponentially small. The projection is used only in this upper integration. The nonlinear curvature outside the linear curl image has its original nonnegative action.

### Lower integration with the thermal vacuum Pfaffian

In each box damp the Gaussian by $\exp[-\beta^3|X_\partial|^2/2]$ on the internal off-tree boundary coordinates as in [the joined-domain construction](open_box_pressure.md). There are at most $CL^3$ such coordinates. Their undamped covariance norm is at most $CL^4/\beta$ by (2), so the damping loses at most $CL^3(1+\log\beta)$ in the log integral. Under the normalized damped Gaussian the covariance decreases, boundary coordinate variances are at most $\beta^{-3}$, and every internal coordinate still has variance at most $CL/\beta$. Also $\mathbb E\|BX\|^2\le CL^4/\beta$ since the undamped curl covariance is the projection onto its image divided by $\beta$. Wick's formula gives $\mathbb E\sum_e|X_e|^4\le C L^4(L/\beta)^2$. With fixed sufficiently large constants, Markov's inequality and the Gaussian boundary tail thus give joint probability at least $1/2$ to the domain
$$
 \|BX\|^2\le C L^4/\beta,\qquad
 \sum_{\substack{e\\\mathrm{internal\ links}}}|X_e|^4
     \le C L^4(L/\beta)^2,\qquad |X_e|\le\beta^{-1}\quad(e\text{ at boundary}).
$$
These constraints are star-shaped even after the damping is removed. They give $\max_e |X_e|\le C L^{3/2}/\sqrt\beta$. Require every crossing link log to be within $\beta^{-1}$. The product Gaussian integral over this full joined domain, with original $J_0$ densities also on the crossing links, is at least $\prod_{\rm boxes}G_\beta$ times $\exp[-CV(1+\log\beta)/L]$. This uses $O(V/L)$ boundary or crossing links and $O(V/L^4)$ boxes.

For internal faces $\|\Phi(X)-BX\|_2^2\le C\sum_e|X_e|^4$ by the local second derivative bound and bounded incidence. Hence on the joined domain the excess of the original internal Wilson exponent over $\beta\|BX\|^2/2$ is at most $CL^4(L/\sqrt\beta+L^2/\beta)$ per box, by Cauchy–Schwarz and the chord bound by the log. The internal Haar loss costs $C\sum_e|X_e|^2\le C L^4 L/\beta$. The collar loss costs at most $C\sum_f|\Phi_f|\le C L^4(\beta^{-1/2}+L/\beta)$ by smooth positivity near the identity. Every crossing face costs at most $C/\beta$ since its links are crossing or incident to a boundary. These rates divided by volume are bounded by $C(1+\log\beta)/L$.

For completeness the small-domain vacuum insertion must be made without requiring a pointwise determinant lower bound. At every joined $X$, the [thermal ray proof](massless_relative_pressure.md) applies on $|z|\le4$ to the field with all links $\exp(zX_e)$ in this frame. The maximal link log is at most $d'=C L^{3/2}/\sqrt\beta$. The fixed Wilson resolvent bound and the free thermal inverse first moment bound the holomorphic Pfaffian divided by $p(1)$ by $\exp(CV d')$ there, with value one at zero. Removing disk zeros by Jensen and applying Harnack to the nonzero part gives the lower bound $p(1)\exp[-CVd'(1+\log L)]$ for its real mean on $[1-1/L,1]$, as in equation (3) of that proof. The fine Pfaffian on the real interval is nonnegative. Changing all independent logs by this same radial factor keeps them in the joined domain. The Jacobian in this direction costs at most $(1-1/L)^{-12V}$, and the Gaussian weight at $Y/t$ is at most its value at $Y$ for $0<t\le1$. Integrating the ray inequality against the joined reference and restoring the gauge and Haar densities proves
$$
 Z_0\ge p(1)\,\prod_{\rm boxes}G_\beta\,
     \exp[-CV(1+\log\beta)/L] .
$$
Together with the open upper bound this proves the first part of (1).

### The unrestricted source

For the upper bound on $Z_T/(p(1)Z_1)$ use the energy shell $E\le A_0V/\beta$ and the sorted fine singular values of $D$. The [fieldwise capped-log comparison](curvature_chiral_pressure.md) with floor $h=c\beta^{-1/2}$ bounds the logarithm of the capped square-root product relative to $p(1)$ by $C V\beta^{-1/6}$. The complete original top coefficient drops at most $r$ factors by the [ordered rank estimate](integrated_subsupport_rank.md); restoring the caps of those slots costs at most $h^{-r/2}$. This includes exact zeros. The pure-gauge probability outside the shell is at most $e^{-aV}$ with arbitrarily large fixed $a$ by choosing $A_0$; there $T_b\le1$ and $p(1)\ge2^{-12V}$. The [original terminal contact](terminal_normalization_equivalence.md) gives $Z_T\ge2^{-r/2}Z_0$ for the lower side. Combining these bounds gives (1).

Signed by OpenAI Codex.
