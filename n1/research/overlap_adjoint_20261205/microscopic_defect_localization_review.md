# Microscopic defect modes, their thermal limits and their source integrals

Issue #305, C14. Independent derivation at __29ecb7cb6d831372c48e16f5044e3528880ffa21__. Take an admitted invertible neutral thermal overlap $D$ with $\|D^{-1}(x,y)\|\le C(1+d_N(x,y))^{-3}$, uniformly in $N=32b$. Here $d_N$ is lattice distance on the period-$N$ torus. This hypothesis holds in the [thermal Green-kernel examples](microscopic_thermal_green_review.md), including the free field (zero modulation). Change a fixed finite template, with changed-bond endpoint set $S$, in a sufficiently clean buffer as in the [local index theorem](local_charge_insertion.md). Clean buffers give admitted outputs and index increments of the chosen sign and magnitude four. Constants below allow translations, orientations and one or two copies of the fixed templates.

### Uniform localization and the infinite lattice

For $D_1$ after a single change, the Wilson difference is supported on $S\times S$. On the fixed contour of the positive Wilson band, both resolvents have site kernels bounded by $Ce^{-\mu d_N(x,y)}$: conjugation by $\exp[\mu d_N(\cdot,y)]$ changes a nearest-neighbor Wilson matrix by norm at most $C(e^\mu-1)$, which can be made smaller than half the contour separation. The resolvent identity integrated over the contour therefore gives
$$
 \|(D_1-D)(x,y)\|
 \le C e^{-\mu d_N(x,S)-\mu d_N(y,S)} .
 \tag{1}
$$
For any unit vector $v\in\ker D_1$, apply $D^{-1}$ to $Dv=-(D_1-D)v$. The source on the right is bounded by $C e^{-\mu d_N(x,S)}$ by Cauchy–Schwarz. The inequality $1+d_N(x,S)\le (1+d_N(x,y))(1+d_N(y,S))$ and summability of the exponential give
$$
 |v(x)|\le C(1+d_N(x,S))^{-3},\qquad
 \sum_{\substack{d_N(x,S)>h\\\mathrm{sites}}}|v(x)|^2\le C(1+h)^{-2}.
 \tag{2}
$$
The last bound uses at most $C(1+j)^3$ sites at distance $j$ from a fixed-size support. The estimate holds for the entire actual kernel, with any accidental zero modes included. A sufficiently large fixed core captures at least one half of the norm of each unit vector in it, so its dimension is bounded by the number of spin-color coordinates on this core.

On the identity background place the same signed link template at the origin on increasing tori. Choose centered fundamental boxes and move the thermal sign to their boundary by scalar spin-frame choice. Extend four orthonormal finite-volume zero modes of the index-selected chirality to be zero off each box. By (2), their mass outside a fixed-radius box is uniformly small. Diagonal extraction on finite boxes followed by (2) gives strong convergence in $\ell^2(\mathbb Z^4)$ of all four along one subsequence. The limits retain chirality and orthonormality.

The finite-range infinite-lattice Wilson stencil with this one defect obeys the same gap: test $H_\infty^2\ge1/2$ on finitely supported vectors using equality with sufficiently large torus stencils on their expanded supports, and extend by density. The uniform norm bound passes in the same way. Hence the binomial sign polynomials of [the index proof](local_charge_insertion.md) converge uniformly in operator norm for the torus and infinite matrices. For a fixed finitely supported test, the adjoint overlap polynomial agrees with the infinite one on a sufficiently large centered torus at every fixed polynomial order. Taking the cutoff limit at that order and then the order to infinity gives $\langle D_\infty^*u,v\rangle=0$ for every such test $u$ and each of the four limits. Therefore the specified compact infinite-lattice defect has at least four normalizable zero modes of the indicated chirality. This argument supplies a lower bound on their multiplicity.

### One defect and a neutral pair

For a single output retain four orthonormal genuine zero modes of the required chirality. For two opposite changes at distance $R$ between their changed supports, construct $D_1,D_2$ by putting each defect separately on the identical neutral input. Retain four orthonormal index-selected modes on each. The two sets have opposite exact chiralities and are mutually orthogonal as vectors on the same original fine space. Denote the resulting isometry of four or eight columns by $V$, and the actual output overlap by $D'$. For a pair, $(D'-D_1)v$ for a column from $D_1$ is bounded at $x$ by $C(1+R)^{-3} e^{-\mu d_N(x,S_2)}$ by (1)–(2) and the triangle inequality. The same holds with the labels reversed, and for the adjoint differences since the endpoints in (1) can be exchanged. Normality of $D_i$ means that both $D_i v$ and $D_i^*v$ vanish on each original mode. Thus there are eight orthonormal trial modes with both residuals bounded in norm by $C(1+R)^{-3}$ on the actual paired field. Singular-value min–max gives eight singular values at most $C(1+R)^{-3}$. For a single change both residuals vanish.

In the prescribed $Q_b$ every fine-site summand has weight $b^{-2}$ times a unitary spin-color transport, and each site belongs to one terminal cell. Summing (2) in absolute value costs at most $CN$. Since $N=32b$ and the terminal dimension stays fixed, the outgoing projection satisfies $\|Q_bV\|\le C/N$, even if the insertion changes its transport matrices. We next retain this factor on **both** sides of the source determinant.

### Determinant relative to the incoming massless vacuum

Write $D=U|D|$ for its polar decomposition and $L'=D'+tQ_b^*Q_b$ for the actual shifted output, $t=(bc_b)^{-1}$. Introduce the matrix
$$
 A=|D|^{-1/2}U^*L'|D|^{-1/2},\qquad
 |\det A|=|\det L'/\det D|.
$$
The neutral input is normal, so $U$ commutes with $|D|$. From the inverse kernel, the norm of $D^{-1}$ on a single site column is uniformly bounded by square summability, whereas $\|D^{-1}\|\le CN$ by the row and column sums. For a unit site vector $e$,
$$
 \||D|^{-1/2}e\|^2\le \|e\|\,\||D|^{-1}e\|
 =\|D^{-1}e\|\le C .
$$
This also bounds a half-inverse on any vector by a fixed constant times the sum of its site norms. Expand (1) into site blocks, and take the trace norm after multiplication by the two neutral half-inverses. The sum of the block bounds in (1) is finite uniformly. For a pair telescope the two Wilson-sign changes, each satisfying (1) on its own support. The terminal addition costs at most $t\,\operatorname{rank}(Q_b)\|D^{-1}\|\le C$. Consequently $\|A-1\|_1\le C$.

Use the column spaces of $F=|D|^{1/2}V$ on the right and $E=|D|^{1/2}U^*V$ on the left. Both Gram matrices are bounded above and uniformly positive. To see the lower bound, take a fixed-radius set of site coordinates around the one or two defect supports, with coordinate projection $\chi$. Equation (2) gives $\|\chi Vw\|\ge\|w\|/2$ for every coefficient vector $w$ by taking the radius sufficiently large (there are at most eight columns). The estimate on the half-inverse at each site bounds $\|\chi |D|^{-1/2}\|$ independently of $N,R$, hence $\|Fw\|\ge c\|w\|$. Since $E=U^*F$, its Gram matrix is identical.

Set $\delta=N^{-3}$ for a single defect and $\delta=(1+R)^{-3}$ for a pair. The exponentially concentrated adjoint and direct residuals above have $\ell^1$ norm bounded by $C\delta$ for a pair. Multiplication by either neutral half-inverse preserves this bound in $\ell^2$. The terminal residual after this half-inverse costs at most $Ct\|D^{-1}\|^{1/2}\|Q_b V\|\le CN^{-3/2}$. On the thermal torus $R\le 2N$, so $N^{-3/2}\le C\delta^{1/2}$ also for the pair. It follows that
$$
 \|AF\|+\|E^*A\|\le C\delta^{1/2},\qquad
 \|E^*AF\|=\|V^*L'V\|\le C\delta .
 \tag{3}
$$
The second estimate retains $t\|Q_b V\|^2\le CN^{-3}$, together with the above bound on $D'V$. Replacing $F,E$ by orthonormal bases of their ranges costs only their bounded inverse Gram factors.

Let $\Pi_F,\Pi_E$ project orthogonally onto those ranges of common dimension $k$, where $k=4$ for one defect and $k=8$ for the opposite pair. Multiply $A$ on the right by $1+(\delta^{-1/2}-1)\Pi_F$ and on the left by $1+(\delta^{-1/2}-1)\Pi_E$. The result differs from identity by an operator of trace norm at most $C$: besides $A-1$, the three terms have ranks at most $k$ and norms bounded by (3) after multiplication by respectively $\delta^{-1/2}-1$, $\delta^{-1/2}-1$, and $(\delta^{-1/2}-1)^2$. The resulting determinant has modulus at most $e^C$. Each scaling has determinant $\delta^{-k/2}$, which gives
$$
 \frac{T_b(U')}{p(U)}
 =c_b^{r/2}|\det A|^{1/2}\le C\delta^{k/2}
 =
 \begin{cases}
 C N^{-6},&\text{one defect},\\
 C(1+R)^{-12},&\text{two opposite defects}.
 \end{cases}
 \tag{4}
$$
The proof permits further accidental small eigenvalues and even a singular lifted output.

### Integrated estimates and their domain

For each allowed placement the [injective Haar-preserving insertion](sparse_physical_source_surgery.md) increases the Wilson energy by at least any prescribed $a<2\pi^2$ after fixing the sample sufficiently fine and then the input buffer sufficiently clean. The positive collar ratios on changed faces cost a bounded factor per defect. The pair estimate uses disjoint buffered defects and hence the action increment at both supports. Inverting each placement on its image, (4) bounds its source integral by the corresponding right side times $Ce^{-a\beta}$ for one defect or $(Ce^{-a\beta})^2$ for two, times the original incoming vacuum integral. Each such restricted vacuum integral is bounded by $Z_0$.

For at most $C N^4$ one-defect placements, both signs included, the union consequently contributes at most $C N^{-2}e^{-a\beta}Z_0$. For opposite pairs with $R\ge h$ each first placement has at most $C(1+j)^3$ partners at distance $j$. Replacing finite-support distance by center distance shifts it by a fixed constant and changes these bounds only by constants. The sum of $(1+j)^{3-12}$ for $j\ge h$ is at most $C(1+h)^{-8}$. The union therefore contributes at most $C N^4 e^{-2a\beta}(1+h)^{-8}Z_0$. No division by a count of preimages occurs. These image contributions concern input fields with the common inverse-kernel bound and all prescribed clean buffers. The bound on $Z_0$ uses positivity and does not assert a lower bound on the probability of this input class.

I accept [the zero-mode theorem](microscopic_defect_zero_modes.md), Git blob __e31d796b205f4c2fa6c6dc5f3a6cb3651c0ab5ef__, including its infinite-volume lower bound on the nullity and the finite-volume decay estimate on the stated thermal input families. Equations (3)–(4) here independently give the source gains for one defect and a separated opposite pair.

Signed by OpenAI Codex, independent reviewer __source_review__.
