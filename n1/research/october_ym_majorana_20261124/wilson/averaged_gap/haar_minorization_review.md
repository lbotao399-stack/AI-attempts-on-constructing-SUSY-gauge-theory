# One-soft-block averaged Gram bound

Independent mathematical review by OpenAI Codex, 26 November 2026. Audited against PR167, commit `4554ba9c48940114ffe0a37a03b298b3ee4cf39b`, its cited N15 kernel, and the original October probability kernel. No repository files were edited.

## Conditional link law and path count

Fix the original fine field $U$ and the complete October tag. The original intermediate-link density factors over positive oriented bonds. At bond $e$ with prediction $P_e$, its density relative to probability Haar is $\exp(z\operatorname{Re}\operatorname{Tr}(V_eP_e^{-1})/2)/Z(z)$, where $z=\beta\,\mathrm{penalty}\ge0$ and $Z(z)=2I_1(z)/z$, continued by $Z(0)=1$. This follows from the fundamental $SU(2)$ price $1-\operatorname{Re}\operatorname{Tr}/2$ and the unit-quaternion Haar density $(2/\pi)\sin^2\theta\,d\theta$ for eigenangle $0\le\theta\le\pi$. Here $I_j$ is the modified Bessel function of integral order $j$. Thus
$$
a(z)=\frac{z e^{-z}}{2I_1(z)},\qquad a(0)=1
$$
is the exact single-bond Haar minorant, uniform in the prediction. Different bonds can be represented using independent Bernoulli marks of parameter $a$. At a marked bond the entire rotation is Haar. The scalar thermal seam sign is fixed by the oriented bond. Every monotone path between the same endpoints has the same seam sign, including cells meeting the seam. The shortest paths use only internal cell edges. The comparison is conditional on the exact tag, and afterwards the tag probabilities sum to one. [October density][noise] · [Price][price] · [Physical path averages][pr]

In one centered $3^4$ cell the zero offset is the root. An offset with $k$ nonzero coordinates, $0\le k\le4$, has $k!$ monotone paths, each contributing its adjoint rotation with coefficient $1/(9k!)$ in the row of $Q_2$. Spins pass unchanged. A shortest-path subcube has $k2^{k-1}$ edges for $k\ge1$. Its endpoint is incident on $8-k$ internal cell edges, $k$ of them already in the subcube. Marking their union costs $a^{k2^{k-1}+8-2k}$; the root costs $a^8$. Conditional on marks, Haar gauge rotation at the endpoint kills all cross terms with other endpoints. At the root, apply the common left rotation to all nonempty paths. Two distinct paths to the same endpoint differ on an edge used just once; its Haar adjoint has zero mean. Each surviving diagonal word is a unit matrix in the Gram. Thus the proposed lower bound $a^{32}/1944$ holds.

A sharper count needs only selected edges of an individual path. Mark its last edge and every second preceding edge, and every outward continuation edge from its endpoint. The selected edges determine the whole path up to its endpoint: the intervals before and between them have at most one undetermined step, whose endpoints fix it. A different monotone path omits some selected edge, or extends this prefix through an outward edge absent from it. In either case the Haar integral of their cross term is zero. The empty path requires its eight possible continuations marked. Conditional on the marks, each such isolated word splits orthogonally from all other words, leaving a nonnegative Gram for the rest. For fixed depth $k$, its event uses $\lceil k/2\rceil+2(4-k)$ distinct edges. Summing the $k!$ diagonal contributions therefore gives the pointwise-in-$U$ annealed lower bound
$$
\mathbb E(Q_2^\dagger Q_2\mid U)\,\ge\
\min_{0\le k\le4}\frac{a(z)^{\lceil k/2\rceil+2(4-k)}}{81k!}\,I .
$$
This also proves the proposed full-path version with exponent $8-k$.

## Gauge rotations on each cell parity

A stronger bound uses the exact conditional law. For the centered bond with density $e^{t\cos\theta}/Z(t)$ denote its adjoint rotation by $R$. The normalized character averages of the spin-one and spin-two representations are
$$
b(t)=I_3(t)/I_1(t),\qquad d(t)=I_5(t)/I_1(t),\qquad b(0)=d(0)=0 .
$$
Indeed multiplying the spin-$j$ character $\sin((2j+1)\theta)/\sin\theta$ by the Haar eigenangle density and integrating gives $(2j+1)I_{2j+1}(t)/I_1(t)$. For a real unit color vector $u$ the symmetric trace-free matrices transform in the spin-two representation. Centrality yields
$$
\mathbb E R=b(t)I,\qquad
\mathbb E(Ruu^TR^T)=d(t)uu^T+\frac{1-d(t)}{3}I .
$$
The least eigenvalue of $3\operatorname{Cov}(Ru)$ is
$$
\lambda(t)=\min\{1-d(t),\ 1+2d(t)-3b(t)^2\},
\qquad \lambda_*(s)=\min_{0\le t\le s}\lambda(t)>0 .
$$
Positivity follows from the strictly positive continuous density on the full group, since a nonzero linear form cannot be constant on the unit sphere. The bound also holds after fixed left or right rotations and inversion.

Let $T_x$ be the signed average of the $k!$ transport matrices from offset $x$ back to the root, including the spin-independent thermal seam. Set $T_0=I$. Fix either parity of the cell, and adjoin independent Haar vertex variables $g_x$ for its vertices, setting all other vertex variables to the identity. Change link variables to $V_{uv}=g_u W_{uv}g_v^{-1}$. For each fixed set of vertex variables the Haar product Jacobian is one. Conditional on $W$ the vertex variables are independent, since an internal edge has just one endpoint of the selected parity. The logarithm of its density contributes a real linear form in the four unit-quaternion coordinates of that endpoint variable; the coefficient vector has length $z$. Consequently the conditional density at $x$ is a fixed quaternion translate of $e^{t\cos\theta}/Z(t)$ for some $t\le(8-k)z$. This change of variables is performed for a single cell's expectation after integrating out unused edges at the fixed tag.

In the row norm the common root rotation cancels. For a real site-vector $v_x$ the remaining summand at $x$ is $T_x(W)\operatorname{Ad}(g_x)^{-1}v_x/9$, including $x=0$. Independence makes the variance of the row sum equal the sum of its conditional variances. Its conditional squared mean is nonnegative. Each selected $x$ supplies at least
$$
\frac1{81}\lambda_*((8-k)z)
\frac{\|T_x(W)\|_F^2}{3}\,\|v_x\|^2 .
$$
Here $\|\cdot\|_F$ is the Frobenius matrix norm. This norm of $T_x$ is invariant under independent rotations at both endpoints, so its expectation under the augmented law equals its expectation under the original conditional law of $V$. Average the bounds for the two parities; this costs $1/2$. Real and imaginary parts and the four spin components add independently.

At depths zero and one $\|T_x\|_F^2/3=1$. At depth two $T_x$ is the signed average of two $SO(3)$ rotations $R,S$, and $\operatorname{tr}(R^T S)\ge-1$ gives $\|T_x\|_F^2/3\ge1/3$. For depths three and four condition on every edge except those going from depth one to two in the subcube leading to $x$. At depth three the six such edges enter six different paths. Each term has a rotation prefix and suffix. The middle rotations are independent and have means $b(z)$ times fixed rotations. The sum of the six conditional entrywise matrix variances, divided by the normalized-average denominator $6^2$, gives $\mathbb E\|T_x\|_F^2/3\ge(1-b(z)^2)/6$.

At depth four there are twelve middle edges, each contributing a unitary one-edge prefix, its own rotation, and an average of two suffix rotations. The latter has squared Frobenius norm at least one by the depth-two argument; the suffix seam signs agree. Each contribution has weight $1/12$. For fixed prefix and suffix matrices with one a rotation, the expected squared norm of the centered term is $(1-b(z)^2)$ times the squared Frobenius norm of the other. Distinct middle-edge terms are conditionally independent; the squared conditional mean is nonnegative. Therefore $\mathbb E\|T_x\|_F^2/3\ge(1-b(z)^2)/36$. In order of depth set
$$
(h_0,h_1,h_2,h_3,h_4)
=\left(1,1,\tfrac13,\tfrac{1-b(z)^2}{6},\tfrac{1-b(z)^2}{36}\right).
$$
Summing the disjoint cell contributions and taking the tag average gives
$$
\boxed{\quad\mathbb E(Q_2^\dagger Q_2\mid U)\ge\Delta(z) I,\qquad
\Delta(z)=\frac1{162}\min_{0\le k\le4}\lambda_*((8-k)z)h_k>0 .\quad}
$$

## Exact large-coupling limit and scope

For $t>0$, the variable $X=t(1-\cos\theta)$ has density proportional to $e^{-X}\sqrt{X(2-X/t)}$ on $[0,2t]$. Dominated convergence gives convergence of all its moments to those of the density $e^{-X}\sqrt X/\Gamma(3/2)$; its first two moments are $3/2$ and $15/4$. The rotation axis $n$ is independent and uniform on $S^2$. Write $B=1-(n\cdot u)^2$, with moments $2/3,8/15$. Then
$$
t(1-u^T R u)=(4X-2X^2/t)B,\qquad
\lim_{t\to\infty}t(1-b(t)^2)=8,\quad
\lim_{t\to\infty}3t^2\operatorname{Var}(u^T R u)=48 .
$$
For the transverse component, $\operatorname{tr}\operatorname{Cov}(Ru)=1-b(t)^2$. Its two eigenvalues agree. This gives $\lim_{t\to\infty}t(1-d(t))=12$. Hence $\lim_{t\to\infty}t^2\lambda(t)=48$, and the same holds for $\lambda_*(t)$ by positivity on compact intervals and the eventual two-sided estimates for $t^2\lambda(t)$. The depth-three and depth-four coefficients of $z^3\Delta$ before the minimum are respectively $384/(162\cdot25\cdot6)$ and $384/(162\cdot16\cdot36)$. The other three diverge. Thus
$$
\lim_{z\to\infty} z^3\Delta(z)=\frac1{243}.
$$
One may take the maximum with the marked-path bound above at every $z$. With the previously verified bare recentering estimate on its N15 mass cap, $\mathbb E\operatorname{Re}L_2\ge[3m/(1+m)+\Delta(z)]I$, positive for $m>-\Delta(z)/(3+\Delta(z))$ in that cap. The average is over one original normalized October gauge transition at fixed $U$. The Schur inverse, Pfaffian-weighted body, normalized source quotient and multiscale connected activities are distinct quantities. This result gives an averaged Hermitian-part estimate at one soft second block.

[noise]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L44-L74
[price]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L112-L143
[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md

## Center and nearest-shell data for the original negative mass

At depth zero or one $T_x$ is orthogonal. The conditional variance summed over all three color output components is then exactly $(1-b(t_x)^2)\|v_x\|^2/81$. The function $b(t)$ increases for $t\ge0$. Indeed, for $s=|\cos\theta|$ its folded density is proportional to $\sqrt{1-s^2}\cosh(ts)$ and $b=(4\mathbb E s^2-1)/3$. The derivative of $\mathbb E s^2$ is $\operatorname{Cov}(s^2,s\tanh(ts))\ge0$ by monotonicity of both functions. Taking just the root gives $(1-b(8z)^2)P_{\rm center}/81$ as a lower bound on the Gram, where the projection keeps the root in each intermediate cell. Taking just the eight depth-one neighbors, all of the same parity, instead gives
$$
\mathbb E(Q_2^\dagger Q_2\mid U)\ge h P_{\rm shell},
\qquad h=\frac{1-b(7z)^2}{81},\qquad \lim_{z\to\infty}zh=\frac8{567}.
$$
The projection retains those eight intermediate sites per cell, with every spin and color. All eight vertex rotations are independent conditionally on $W$. Summing their variances in the single selected parity costs no factor $1/2$. Cross-cell bonds are absent from each summand in the original row norm.

Let $\psi,y$ be the original fine and intermediate spinors. At fixed $U$, completing the square in the expectation of the joint Hermitian form gives the fine lower form
$$
m\|\psi\|^2+\frac12\sum_{\substack{e\\\mathrm{positive\ fine\ edges}}}
\|\nabla_e\psi\|^2 +\tau\|P_{\rm shell}Q_1\psi\|^2,
\qquad \tau=\frac h{3+h}\le\frac1{244}.
$$
Here $\nabla_e$ is the original thermal gauge-covariant one-edge difference. The completion solves $\min_y(\|Q_1\psi-\sqrt3 y\|^2+h\|P_{\rm shell}y\|^2)=\tau\|P_{\rm shell}Q_1\psi\|^2$. The selected fine sites are the union of eight complete three-cells in each nine-cell, a fraction $s=8/81$.

In one selected three-cell the difference between the full fine squared norm and $\|Q_1\psi\|^2$ is $81$ times the variance obtained by choosing a site uniformly and a shortest transport uniformly at that site. Bound this variance by squared deviations from the spinor at the cell root. Each path to depth $k$ contributes at most $k$ times the sum of its squared covariant edge differences. An edge following $j$ earlier steps lies on a fraction $j!(k-j-1)!/k!$ of paths to a prescribed extending endpoint; multiplication by $k$ gives $1/\binom{k-1}{j}\le1$. It has at most $3^{3-j}$ extending endpoints. The loss is at most $27$ times the sum of internal squared covariant differences.

On a nine-cell put $f_x=\|\psi_x\|$. The scalar Neumann Poincaré constant for the sum of squared positive edges is $C_9=1/[4\sin^2(\pi/18)]<9$ by the one-dimensional discrete cosine basis, tensor products and strict concavity of sine between 0 and $\pi/6$. The scalar differences are bounded by the covariant ones. For the projection $P$ onto the selected fine sites, decompose $f=\bar f+(f-\bar f)$ into its cell mean and its orthogonal complement. Since $\|P\bar f\|^2=s\|\bar f\|^2$, for $0<\varepsilon<1$ Young's inequality gives
$$
\|P f\|^2\ge (1-\varepsilon)s\|f\|^2-
\left[(1-\varepsilon)s+(1-\varepsilon)/\varepsilon\right] C_9
\sum_{\substack{e\\\mathrm{internal\ nine\!-cell\ edges}}}|\nabla_e f|^2 .
$$
Consequently the fine lower form is at least $[m+(1-\varepsilon)s\tau]\|\psi\|^2$ whenever
$$
\tau\{27+C_9[(1-\varepsilon)s+(1-\varepsilon)/\varepsilon]\}\le 1/2 .
$$
The choice $\varepsilon=1/2$ works throughout $0<\tau\le1/244$. The choice $\varepsilon=\sqrt\tau$ works for all sufficiently small $\tau$ and gives
$$
\lim_{z\to\infty} z(1-\sqrt\tau)s\tau
=\frac{64}{137781}.
$$
These are sufficient widths for the original negative mass in the averaged joint Hermitian form. Strict positivity on the fine spinor implies a positive joint lower bound by the completed square with intermediate coefficient $3I+hP_{\rm shell}\ge3I$ and shift from the fine slot of norm at most $1/\sqrt3$. The inverse and Pfaffian of an individually sampled joint matrix can behave differently. The frozen pure-gauge theorem $\mathrm{commencement}$ supplies, for every prescribed fixed penalty $b>0$, a run and pillars with exactly that penalty and the complete $\mathrm{Broad}$ package. Thus a sufficiently small positive $b$ can be prescribed before choosing a pure-gauge witness. With $z=\beta b$ the sufficient coefficient in units $1/\beta$ becomes $64/(137781 b)$. Choosing $b$ changes the witness and supplies no coupled Majorana multiscale trajectory. [Pure-gauge existence at prescribed penalty](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/R2I/Campaign/Accepted.lean#L169-L179)
