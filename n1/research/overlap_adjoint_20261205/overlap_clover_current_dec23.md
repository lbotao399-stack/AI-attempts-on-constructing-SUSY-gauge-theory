# Measuring the local overlap current coefficients at the actual sea mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap B08.5, E09 and E10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the local rows and their joint limit](overlap_clover_limits_dec23.md)
through **b4a12115ffd35a122659c48296e409ca19a85567**.
The two-field test below holds at every $0\le m\le1$,
including the chosen zero bare mass.

## 1. Full response

Let $f$ be a real smooth compact profile with
$\int f^2\,d^4X=1$. For a column $h_{i,p}$ of type
$i=Y,P$ and increasing plane $p$ use the original
equation and the physical current powers
$$
 \begin{aligned}
 E_{i,p}(f)&=a^{3/2}\sum_{x\ {\rm sites}} f(ax)
                     h_{i,p}(x)\cdot(D_m\lambda)(x),\\
 J_\mu(A,f)&=a^{1/2}\sum_{x\ {\rm sites}} f(ax)
       \sum_{\substack{j,q\\{\rm types,\ planes}}}
                 A_{\mu,jq}\,[h_{j,q}(x)\cdot\lambda(x)] .
 \end{aligned}
$$
Here $A_{\mu,jq}$ are spin matrices. The [original
supercurrent (1)](ward20_current_and_defect.md),
blob **b329e53892664337843c780a5750c964309e57af**,
uses $A_{\mu,Yq}=\gamma^{\rho\sigma}\gamma_\mu$ for
$q=\rho\sigma$ increasing, and $A_{\mu,Pq}=0$.
The two orders cancel the original half of the plane sum.
This gives the smearing of $S_\mu/g$ with engineering
dimension $7/2$, with no rescaling of the overlap kernel.

Measure the matrix with current **first**. Then
$$
 \boxed{\begin{aligned}
 R_{\mu,ip}&=a^2\langle J_\mu(A,f) E_{i,p}(f)^T\rangle_m C
     =-\sum_{j\ {\rm types}} A_{\mu,jp} (H_p)_{ji},\\
 (H_p)_{ji}
   &=a^4\sum_{x\ {\rm sites}} f(ax)^2
                \langle h_{j,p}(x)\cdot h_{i,p}(x)\rangle_m,\\
  \sup_{\substack{0\le m\le1\\i\ge j+c_0\\
                          p\ {\rm planes}}}\|H_p-G\|
   &\le C_f\beta^{-1/60} .
 \end{aligned}}                                                     \tag{1}
$$
Only in the supremum $i,j$ are the volume and cutoff
exponents of the target. In fact
$D_m^{-1} C^{-1}D_m^T=C^{-1}$ on invertible fields.
The positive exponent gives $-C^{-1}$ in field order.
The undivided identity of [massless contacts (1)](overlap_massless_contacts_dec23.md)
extends to all fields by continuity in $m$. The site
weight is $a^2a^{1/2}a^{3/2}=a^4$.

For different planes reflect a spatial axis occurring in
only one through the common site. By [the reflection lift](e01_symmetry_audit.md),
blob **a0ca962a332b4d341d1352ea2f06fbb30d8a1c9a**,
$\mathrm i\,\mathrm{chir}\,\gamma_j$ preserves $C$ and
changes just the sign of $\gamma_j$ under conjugation.
The sign reversal of the Hermitian kernel cancels the
chirality reversal in the overlap. The temporal seam is
unchanged. The gauge factors and the positive Pfaffian
magnitude are unchanged. The four leaves are permuted,
with reversed orientation on the planes containing this
axis. This acts on $Y,P$ by the same plane signs, also
at rank loss. The two-plane product is odd, so its
expectation vanishes site by site. This argument uses no
reflection symmetry of $f$. The remaining estimates are
[projection (3)](overlap_clover_projection_dec23.md)
with fixed spin components paired by $C^{-1}$.

Since $G$ is strictly positive, the norm of $H_p^{-1}$
is at most $2/\lambda_{\min}(G)$ eventually, where
$\lambda_{\min}$ denotes the least eigenvalue.
At fixed plane, in the two type columns, $A=-R H_p^{-1}$
exactly. The $Y$ response of the original current
before multiplying by $a^2$ has operator norm at least
$3\kappa/(2a^2)$ eventually for each plane, since the
spin product is unitary. This also detects a term on
a complementary plane if inserted into the current.

## 2. The two temporal coefficients

Use [$S_4,T_4$](ward_mass_response.md),
blob **bfeb3590a2e32586bb552a71563ea9ea547b0acd**.
For $z_S S_4/g+z_T T_4/g$ put $H_{p}^{Y}=(H_p)_{YY}$.
For $1\le i<j\le3$ the responses in the increasing
planes are
$$
 \begin{aligned}
 R_{4,Yij}&=-z_S H_{ij}^{Y}\gamma_i\gamma_j\gamma_4,\\
 R_{4,Yi4}&=(z_T-z_S)H_{i4}^{Y}\gamma_i .
 \end{aligned}                                                       \tag{2}
$$
Indeed $\gamma_i\gamma_4\gamma_4=\gamma_i$ and
$F_{4i}=-F_{i4}$. Thus the temporal mixing current has
the negative of the supercurrent's electric coefficient.
Take the trace against each indicated unitary's adjoint
divided by four. The matrix acting on $(z_S,z_T)$ has
rows $(-H_{ij}^{Y},0)$ and $(-H_{i4}^{Y},H_{i4}^{Y})$.
Its determinant tends uniformly to $-9\kappa^2$.
Boundedness of both unscaled responses without contact
counterterms would force $|z_S|+|z_T|\le C a^2$.
This local test cannot replace the separated Ward
determinant at $N/3$.

For any fixed $r$ currents and the other fields on the
positive window, multiply by $a^{2r}$ and use limits (1)
with those ordinary spin rows to read off the leading
coefficient at power $a^{-2r}$. At zero mass this works
on the balanced degrees as well. To remove the equation
contacts of the physical currents exactly, multiply by
the inverse of the factor in [bands (1)](overlap_clover_bands_dec23.md) restricted to
the current columns, with these columns carrying
$a^{-2}$, at fixed links before integration. The actual
matrix $M$ is required. Its mean alone does not give
this identity in higher orders. Neither this local
subtraction nor (2) proves a conserved current.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
