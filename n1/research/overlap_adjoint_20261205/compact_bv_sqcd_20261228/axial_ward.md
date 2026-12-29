# An exact local R and flavor Ward equation in the interacting integral

This is a finite-cutoff result with **all** quark, squark and gluino interactions of [the regulator](regulator.md). At the anomaly-free charges satisfying [the complete-collar test](winding.md#1-the-criterion), we exhibit a gauge-invariant exponentially local current whose only Ward terms are the specified source contacts. For anomalous charges the remaining term is a cell integral, with its sign fixed. This does not give supersymmetry of the microscopic action. Its compatibility with the formal supersymmetry ghost is treated [separately](rigid_extension.md).

## 1. One generator and its localization

On the real matter space $W$ let $V$ be real skew and $A$ purely imaginary symmetric, both commuting with every gauge action. Thus $V+A$ is anti-Hermitian on $E=W_{\mathbb C}$. Let $i q_\lambda$ be the generator on the positive chirality gluino, $q_\lambda$ real, and set
$$
          B=V+A+i q_\lambda I,\qquad
          \mathcal W'(\phi)^T B\phi=2 i q_\lambda\mathcal W(\phi).             \tag{1}
$$
A constant in the superpotential may be discarded. Use equal soft scalar masses on spaces mixed by $B$. An R generator has $q_\lambda=1$ and $B=i r I$ in the simplest matter case. An ordinary flavor generator has $q_\lambda=0$. Individual generators may be combined by linearity.

For the gluino take $V_\lambda=0,A_\lambda=i q_\lambda I$. For the quark take $V_\psi=V,A_\psi=A$. Denote the column $(\eta,X_\eta)^T$ by $\Psi_\eta$, retaining the positive free exponent of Regulator. Define
$$
      T_D=\begin{pmatrix}\Gamma(1-D)&\Gamma\\ \Gamma D&0\end{pmatrix},
      \qquad
      \delta_\alpha\Psi_\eta=\alpha(V_\eta+A_\eta T_D)\Psi_\eta,\qquad
      \delta_\alpha\phi=\alpha B\phi .                                       \tag{2}
$$
Here $\alpha$ is a real scalar site profile multiplying the **output**, and $\bar\phi$ has the conjugate variation. Use the corresponding $D$ in each block. All displayed color/flavor matrices commute with $D,\Gamma,C$ because the transport in the real frames does. The link field is fixed. Since $L_\eta=\eta+X_\eta$ transforms by $\alpha(V_\eta+A_\eta\Gamma)$, the entire local algebraic interaction is invariant site by site. For example $\phi^\dagger H_a$ transforms by the negative of $B$ on its right, canceled by the positive-chirality matter and gluino variations. Differentiating (1) once gives equivariance of the gradient with its overall phase, hence invariance of its norm. Differentiating twice gives precisely the transformation of the Hessian that cancels the two matter fermions. The negative-chirality terms have conjugate matrices. The moment potential is fixed by unitarity and commutation with $H_a$.

With unit profile the transformation is also an invariance of the free exponents. At general profile its physical Berezin divergence on a single block is
$$
       -\sum_x\alpha_x\,\operatorname{tr}_{s,W}
                           [A_\eta\Gamma(1-D)]_{xx} .
$$
The trace of the vector part is zero in both odd columns. On the scalars the real Jacobian is one, also locally. Write $\nu_A(x)$ for the sum of the site traces **without** the minus. It includes the imaginary charge itself. Diagonalize $A_\eta$ by a real orthogonal change of basis, giving eigenvalues $i q_j$ on real invariant subspaces $R_j$. Then $\nu_A(x)=i\sum_j q_j\nu_{R_j}(x)$ including the gluino. The same decomposition defines $q_A(K_x)$ and $J_A$ in [Local descent (1)](index_current.md#1-result). Equivalently insert $A_\eta$ in the color trace and use linearity, with the real current taken before multiplication by $i q_j$. These traces are independent of bases and linear in the generator, including for noncommuting flavor generators in separate variations. For example $A_\eta$ commutes with the full cubical extension by equivariance of all its matrix operations. These formulas need no choice of an eigenspace basis varying with the links.

## 2. The current and all source contacts

Use the edge convention $\nabla_e\alpha=\alpha_y-\alpha_x$ on $e=(x,\mu)$ from $x$ to $y=x+\hat\mu$. The variation of the full density is
$$
   \delta_\alpha\rho=\rho\sum_e(\nabla_e\alpha)\,K_e,\quad
   K^{\rm scalar}_{xy}=
            \phi_x^\dagger W(U_{xy}) B\phi_y-
            \phi_y^\dagger W(U_{xy})^{-1}B\phi_x .                            \tag{3}
$$
The fermion contribution is specified as follows, before any integrations:
$$
  \sum_e(\nabla_e\alpha)K^{\rm ferm}_e
   =\tfrac12\sum_\eta\eta^T C
        \left([D,\alpha V_\eta]+
            (1-2D)\Gamma[\alpha A_\eta,D]\right)\eta .                       \tag{4}
$$
To fix a particular current, in each commutator replace every scalar endpoint difference by its signed sum of edge increments on a shortest coordinate path, averaging over shortest coordinate orderings and ties. For instance $[\alpha A,D]_{xy}=(\alpha_x-\alpha_y)A D_{xy}$ uses a path from $y$ to $x$. This also specifies the terms in (4) with two consecutive kernels. The path is only for distributing the scalar profile, with no extra color parallel transport in it.

The proof of (4) is useful for the auxiliaries. The $V$ transformation is ordinary skew variation on both columns. For the $A$ part the terms linear in $X$ cancel since $C,\Gamma$ have $\Gamma^T C=C\Gamma$ and $\alpha A$ is symmetric. Antisymmetrizing the remaining quadratic form gives the matrix before $C$ as
$$
      (1-D)\Gamma\alpha A D+D\Gamma\alpha A(1-D)
                               =(1-2D)\Gamma[\alpha A,D] ,
$$
where the rightmost copies of $\alpha A$ cancel by Ginsparg–Wilson. For the vector part one gets $[D,\alpha V]$ directly. The scalar formula follows by varying the two cross terms in each hopping norm. This proves (3)–(4). The unvaried collar multiplies every term, with no logarithm used.

Let $\mathcal I$ denote the single undivided vacuum functional with all the columns. Set
$$
           \mathcal J_e=K^{\rm scalar}_e+K^{\rm ferm}_e+J_A(e).
$$
Then for an arbitrary ordered insertion $O$,
$$
    \boxed{\displaystyle
        \mathcal I(\delta_x O)=
          \mathcal I\!\left(\big[\operatorname{div}\mathcal J(x)
                                             +q_A(K_x)\big]O\right) .}        \tag{5}
$$
Here $\delta_x$ is (2) at profile $1_x$. Indeed integrating the divergence of the even field $\delta_\alpha$ acting on $\rho O$ yields zero. Its three terms are the insertion contact, $\sum_e\nabla_e\alpha K_e$ and $-\sum_x\alpha_x\nu_A(x)$. Use summation by parts and (1) of Local descent. These arguments hold at each fixed gauge field before its integration. All manipulations in scalar fields are justified for $t>0$ or with the other sufficient integrability conditions of the packet when the symmetry preserves them. Equation (5) passes to the divided functional whenever that one denominator exists, including contact words in singular Pfaffian sectors.

On elementary summed columns and scalars the contacts in (5) are onsite flavor or R actions. On unsummed spinors they are precisely the two rows of (2), including the auxiliary. Gauge-dependent spectators are fixed. The transformation is even, so the ordered sum over varied factors introduces no new odd sign. In particular if the charge combination has vanishing trace form on the algebra of [Winding](winding.md), the last term of (5) is identically zero. Equality of the total charges in the selection rule follows by summing (5). With an anomalous charge the integrated anomaly is precisely the original representation index combination, not a freely adjusted coefficient.

The locality in (3)–(5) refers to the coefficient kernels and link derivatives. The sign series of [Local descent section 3](index_current.md#3-uniform-locality-at-one-split), here on the original lattice, bounds a term of degree $k$ by a polynomial in $1+k$ times $\rho_0^k$ for some fixed $\rho_0<1$, with range $O(1+k)$. The same holds with any fixed number of derivatives. The number of endpoint and intermediate sites contributing through a prescribed edge grows at most polynomially, and routing has length at most the kernel range. Grouping by total degree proves exponential locality for (4), in the sum of absolute values of all its bilinear coefficients, and for (2). The same conclusion for the pure link improvement is the result of Local descent. These estimates do not use a spectral gap for $D$.

## 3. Exact transformations on the physical algebra

On the summed columns the global action is the ordinary chiral action with generators $V_\eta\pm A_\eta$. This gives a compact flavor action for compact unitary flavor groups, or the corresponding circle for commensurate charges after rescaling its period. On the full doubled columns the particular generator (2) need not exponentiate with that period. For instance in coordinates $(\eta,L)$ the homogeneous axial generator on $L=0$ is $-\Gamma D$, whose squared eigenvalues are those of $D^\dagger D$, not necessarily zero or one. No periodicity of this auxiliary lift is used. The exact flavor algebra on all the coordinates instead has the [quadratic BV term](flavor_bv.md).

For $SU(N)$ defining pairs with $N\ge3$ and $\mathcal W=0$, unitary flavor changes on the $Q$ and $\widetilde Q$ summands give $U(f)\times U(f)$ before testing the anomaly. Each anti-Hermitian infinitesimal generator commuting with gauge decomposes uniquely as in section 1 in the real basis. Traceless generators on each summand have zero trace against the color pairing. Opposite common phases give baryon number with zero anomaly too. On the collar satisfying (7) of [Winding](winding.md#5-defining-sqcd-in-sun-and-un) the R charge of each squark is $1-N/f$. Thus (5) gives the local equations for both special unitary flavor groups, baryon number and the continuous R generator with **one physical measure**. The common quark phase has the remaining index $2 f\nu_L$ in the convention with $q_\lambda=0$. A meson has R charge $2(1-N/f)$, a determinant baryon when present has $N(1-N/f)$, and the positive chiral gluino bilinear has charge two. This determines their onsite contacts without assuming their renormalized operator dimensions. In the pseudoreal defining case $SU(2)$ the two flavor summands are equivalent as gauge representations and the same construction includes their unitary mixing. For a pure abelian gauge algebra with no charged matter the adjoint index is zero, with no such axial obstruction.
