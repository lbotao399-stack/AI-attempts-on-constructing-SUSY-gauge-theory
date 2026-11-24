# Every absolute source degree has the same compact variational rate

Human operator Li Botao. OpenAI Codex. Take the original mass domain $|m|\le1/2592$, including the negative first-step thermal root whenever it meets this bound. Keep the normalized steps of the [history variational estimate](variational_history.md). At a fixed history let $F_{j,k}$ be the supremum over $2k$ unit original rows of the modulus of their unnormalized fine Berezin coefficient at zero final spinor, after removing only the known repeated scalar contact $c_j^{6V_j}$. It is the complete alternating complementary-Pfaffian tensor norm for the matrix

$$
C\left[D_W(m)+\frac{2}{3^j-1}Q_{(j)}^\dagger Q_{(j)}\right].
$$

Write $I_{j,k}(V)$ for its integral against the physical fine Wilson weight and all intermediate normalized gauge kernels relative to their common $K_0$ factors, with the terminal gauge field held at $V$. The original normalization $\operatorname{Pf}C$ is retained and has modulus one. Then for every $0\le k\le6V_0$,

$$
\left|-g^2\log I_{j,k}(V)-A_j(V)\right|
 \le C V_0 g^2[1+\log(1/g)] ,\qquad 0<g\le1 ,                    \tag{1}
$$

with a single numerical constant independent of degree, depth, mass, volume and all terminal links. This treats the absolute integrals even where individual fixed-history Pfaffians can change sign. It does not give the signed partition by taking a logarithm of an unsigned integrand.

**A cap interpolation estimate.** Let $F(U)=\|P(U)\|$ be the norm of any finite-dimensional vector-valued function on $SU(2)$ whose restriction to every quaternion great circle has trigonometric degree at most $d=24$. Let $B(A,r)$ be a geodesic cap of radius $0<r\le1$. With normalized group Haar and a constant $c_d>0$ depending only on $d$,

$$
\int_{B(A,r)} F(U)\,dH(U)\ge c_d r^{8d}\max_U F(U).                 \tag{2}
$$

The zero maximum is immediate. From $A$ take a great circle through a maximizer. Multiply the restricted polynomial by $e^{idu}$ to get an ordinary degree-$2d$ polynomial in $e^{iu}$. Use the $2d+1$ nodes $u_l=lr/(4d)$, $0\le l\le2d$. Each pair of distinct nodes has chord separation at least $r/(2\pi d)$. Lagrange interpolation and the triangle inequality bound the maximum on this circle by $(2d+1)(4\pi d/r)^{2d}$ times the largest norm at a node. The derivative along any unit-speed great circle has norm at most $d(d+1)\max F$ by summing $|l|$ times the norms of the Fourier coefficients for $-d\le l\le d$. It follows that a ball of radius $c'_d r^{2d}$ about the selected node, inside $B(A,r)$, has $F\ge c''_d r^{2d}\max F$. The three-dimensional cap measure costs at most three additional powers of this radius in the lower bound. This proves (2) for any choice of tensor norm.

Fix only the original layer of 80-link cell trees by gauge transformations that are identity at the first coarse roots. Product Haar becomes Haar on the mutable links and independent normalized Haar on the removed frames. The first average $Q_1$ is constant in these coordinates. All remaining averages depend only on the intermediate links. Frame rotations on original sources are unitary and preserve the tensor norm. Thus at fixed later fields the pin in the displayed fine matrix is independent of every mutable finest link. The varied hopping bilinear uses only the 24 spin-color positions at its two endpoints. Its thirteenth exterior power vanishes, and one adjoint hop has quaternion degree two. This gives the common degree $d=24$ on each single-link circle for the entire tensor, including at a singular fine precision. [Original minor and cap proof](../wilson/signed_window/sign.md)

**A comparison field independent of the pin.** On every fine torus set the four oriented links everywhere to the constant matrices, in order of the fine axes,

$$
i\sigma_1,\qquad e^{i\pi\sigma_2/4},
\qquad i\sigma_1,\qquad e^{i\pi\sigma_3/4}.
$$

The plaquettes in planes $01$ and $23$ are $-i\sigma_2$ and $-i\sigma_3$, respectively. The two adjoint rotations are half-turns about orthogonal axes. Their stacked differences have squared smallest singular value four. At every fine site the two plaquettes telescope with factor four; every edge belongs to two plaquettes in this chosen pair of planes. Using $\langle\psi,H_0\psi\rangle=\tfrac12\sum_{e\ {\rm fine\ edges}}\|\nabla_e\psi\|^2$ gives $4\|\psi\|^2\le16\langle\psi,H_0\psi\rangle$. The thermal sign cancels around both plaquettes. This bound is preserved on putting the comparison field in the fixed tree gauge. Consequently the true repeated pinned matrix at this one finest field has smallest singular value at least $1/4-1/2592$, **for every choice of intermediate links**. In a unitary skew basis the norm $F_{j,k}$ is the product of the largest $6V_0-k$ pair amplitudes by the [complementary-minor identity](../wilson/signed_window/minor_domination.md). Its value at this field is at least $(1/4-1/2592)^{6V_0-k}$.

Now take radius-$r=g^2$ Haar caps about every mutable finest link and every intermediate link of a minimizing history in this gauge. On this product the gauge energy is at most $A_j+C V_0r+C V_0g^2[1+\log(1/g)]$ by the word lengths and the normalized-kernel estimate. In the integral of $F_{j,k}$ over the finest caps apply (2) one link at a time. At each step use the corresponding value of the comparison link as a lower bound for the unrestricted maximum. This gives $(c_d r^{8d})^{244V_1}(1/4-1/2592)^{6V_0-k}$ for the integral at *every* choice of later links. The other cap measures cost at most $C V_0[1+\log(1/r)]$ in the negative logarithm. This gives the lower integral bound in (1). The upper follows from $F_{j,k}\le10^{6V_0-k}$ and nonnegativity of the exact energy correction. Thus arbitrary terminal fields, all saturated degrees and even exact zeros at the minimizing history are admitted. A fixed row component can vanish identically; the lower estimate concerns the stated norm.
