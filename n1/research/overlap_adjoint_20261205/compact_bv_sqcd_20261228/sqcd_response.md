# A positive scalar response at and just below equal flavor and color

We prove a noncancellation theorem for the [two-color coefficient](sqcd_two.md) at $f=N-1$ and $f=N$. The scalar D interaction is kept exactly. First we identify a strictly positive coefficient of a finite Yukawa polynomial. This gives the ordinary moment at all but finitely many positive Yukawa strengths for any fixed gauge coupling and box. We then give an **explicit polynomial observable** with a strictly positive coefficient at every prescribed pair of positive couplings, including $y=g/\sqrt2$. This latter observable includes bosonic energy insertions. Its degree bound can grow with the box.

## 1. Statements

Use (1)–(5) of Two colors, $A=F=1$, $j\ge1$ fixed, $r=N-2$, $b=f-r\in\{1,2\}$, $v=0$, $u=(2-b)j$. Choose all $c_\ell=c$ nonnegative and positive on a common open set, and the $u$ positive-chirality bilinear profiles nonnegative, each positive on some open set. These are samples of fixed continuous functions on the unit torus. The regions for the spin tests can be disjoint from each other and from the scalar region. At $b=2$ the scalar determinant is a determinant **after** smearing. A single-site word has a special obstruction in this case, explained below.

Write $y$ as an independent real parameter in the residual integral and let
$$
     H(y)=\mathcal H_j[\mathcal R_H\mathcal D_b(c)^j],\qquad
                  L=bj,\quad k=N^2-4 .
$$
For all sufficiently fine fixed lattices and each $g>0$ we have
$$
       \boxed{\displaystyle H(y)=y^{2L}\sum_{\ell=0}^{D} h_\ell y^{2\ell},
                       \qquad h_\ell\in\mathbb R,\quad h_0>0 .}     \tag{1}
$$
Here $D=6V$ suffices, since there are only $12V$ summed gluino coordinates in two colors. The $h_\ell$ depend on the actual inherited collar, $g$, lattice and tests. Consequently the ordinary large-group limit $t^{-\Delta}\langle\mathcal R\,\mathcal D(c)^j\rangle_t$ from (5) of Two colors is positive for sufficiently small positive $y$ and nonzero outside a finite set of positive $y$ at each fixed $g$. The upper powers $\Delta=1,5$ are attained in these cases. On any given countable sequence of these finite data sets with $g$ varying, one common ratio $y/g$ outside a countable exceptional set, arbitrarily close to $1/\sqrt2$, suffices for nonvanishing throughout. This assertion alone does not exclude that precise ratio from the exceptional set.

For the exact bare choice and any other $y>0$, define the large-group scalar energies
$$
       B_2=K_G(\phi)+t\sum_x\|\phi_x\|^2,\quad
       B_4=\tfrac12 g^2\sum_x\|\mu_G(\phi_x)\|^2,\qquad
               n=2N f,\quad p=4kV-2rj+2L .
$$
Use the polynomial in these two real variables
$$
 \mathcal E(B_2,B_4)=
  \left.\left[\prod_{\ell=1}^{D}
            \frac{p+2\ell-\partial_\tau}{2\ell}\right]
       \exp\!\left[-(2nV+2fj)\tau+
              (1-e^{-2\tau})B_2+(1-e^{-4\tau})B_4\right]\right|_{\tau=0}.
                                                                    \tag{2}
$$
Then
$$
 \boxed{\displaystyle
   \lim_{t\downarrow0}t^{-\Delta}
       \langle \mathcal E(B_2,B_4)\,\mathcal R\,\mathcal D(c)^j\rangle_t
   =\frac{C_r(1)}{C_{\rm vac}}
      \left(\frac2{y^2}\right)^{rj}
               \gamma(c)^{rj}\,y^{2L} h_0>0 .}                    \tag{3}
$$
Use the **original** large-group vacuum at the indicated coupling, with no insertion in the denominator. No spinor, gauge or scalar determinant is inverted in (2). This is a response of the specified finite theory, with a mass-dependent scalar energy reading. It does not prove positivity of the ordinary word for every $y$.

## 2. The chiral zero-space polynomial

Work at fixed supported $h$ of defining index $j$. We give the calculation for residual $SU(d)$ with $b\le d$ pairs, $u=(d-b)j$ and $L=bj$, specializing to $d=2$ in (1). Use any real positive definite scalar hopping matrix in the real color basis, including a positive mass if needed for $d>2$, invariant under the flavor symmetries of the original prescription. There are at least $2dj$ adjoint and $2L$ matter positive zero modes. In the free doubled kinetic matrix a principal zero vector with its own auxiliary partner zero is a zero vector, read by the summed column as that same vector. Thus the coefficients below $y^{2L}$ vanish. At that degree all Yukawa factors must hit matter zero modes, and all available gluino slots including the insertions must hit gluino zero modes. Any extra kernel in either block gives zero by counting. All Yukawa factors must have positive chirality. Only even powers occur, since each Yukawa term uses one gluino and each insertion two.

For minimal kernels, write $\mathcal A,\mathcal B$ for the two positive zero spaces, of quaternionic dimensions $dj,L$ respectively. On the scalar real form let $X=X(w):\mathcal B\to\mathcal A$ be the compression of the real color rows $w^T T_a$, diagonal in site and spin. It is quaternionic linear by the common antiunitary $J$ followed by conjugation. The actual positive Yukawa block is $iX$ after removing $C$. Let $U$ denote the compression of the nonnegative profile sum $\sum_i z_i a_i$ to $\mathcal A$ with independent indeterminates $z_i$ for the gluino sources. The degree-$2L$ odd coefficient with those insertions is a homogeneous polynomial $P(\bar w)$, where $P$ is specified by restriction to real $w$. On that real form,
$$
       P(w)=p_{\mathcal A}'p_{\mathcal B}'
          \det_{\mathbb H}(X^*X)
              [z_1\cdots z_u]\det_{\mathbb H}(J_0^* U J_0)          \tag{4}
$$
if $X$ has full column rank. Here $J_0$ is an isometry onto $\ker X^*$, and $p'$ denotes the positive product of the nonzero overlap singular values to the power one half. For deficient rank set the answer to zero. The empty minor is one. This use of $J_0$ is unrelated to the spin matrix $J$.

To verify the orientation, first put finite positive diagonal quadratic sources on both kernels. By [Chiral sectors (3)–(4)](simple_chiral.md#2-the-mixed-determinant-on-the-kernel) the oriented top product on the kernels has the positive convention and outside them supplies exactly the two $p'$ factors. At the degree in question there is no other contraction. On the kernel spaces, before $C$, the symmetric pairing in symplectic frames has blocks
$$
                 \begin{pmatrix} U&i X\\ i X^*&0\end{pmatrix}.
$$
Indeed the transpose for the skew spin form on a quaternionic-linear map gives its ordinary Hermitian adjoint, with the scalar $i$ kept on both sides by bilinearity. For $U>0$ elimination gives positive $X^*U^{-1}X$ in the second block. The product of the two quaternionic determinants is $\det_{\mathbb H}(X^*X)\det_{\mathbb H}(J_0^*U J_0)$ by the orthogonal splitting along the image of $X$ and the determinant of a Schur complement. One may check by complex determinants and positive square roots. The formula extends polynomially to all $U$, including $u=0$. Rank defect gives zero directly by an unpaired vector. This proves (4).

By positivity of the mixed coefficient in Chiral sectors, $P(w)\ge0$ for every **real** $w$. It is positive at a real profile supported where $c>0$ on a nonempty open set of links for all sufficiently fine lattices, by [Yukawa kernel section 5](yukawa_kernel.md) and strict profile compressions in [Complement (1)](complement_kernel.md). That open set has positive plaquette weight and positive reduced determinant (2) of Two colors. The polynomial on complex variables can have a phase. Its values on the real form determine the entire continuation uniquely by homogeneity and polynomiality.

## 3. Scalar integration without dropping the D interaction

At these links write $\mathsf M_c=\sum c_x\widetilde w_x w_x$ in pair notation. The functional on holomorphic polynomials of this matrix obtained by integrating against $P(\bar w)$ with the full bosonic weight is invariant under left and right $SU(b)$. Indeed the Yukawa and kinetic terms have the two special unitary symmetries on the chiral flavors by [Paired mass section 2](paired_mass.md), with determinant one on each multiplicity space. This holds coefficient by coefficient. Consequently in computing that functional one can replace $(\det\mathsf M_c)^j$ by
$$
                a_{b,j}^{-1}(\operatorname{tr}\mathsf M_c)^{L},
       \qquad a_{b,j}=(bj)!\prod_{i=0}^{b-1}\frac{i!}{(j+i)!}>0.   \tag{5}
$$
For detail, averaging the trace power over left $SU(b)$ produces an invariant holomorphic polynomial of degree $bj$. Invariance extends by complexified infinitesimal action to $SL(b,\mathbb C)$, transitive on invertible matrices with the same determinant. Hence the average is a multiple of the determinant power by homogeneity and density. Apply $\det(\partial_M)^j$ at zero. This functional is invariant, gives $(bj)!$ on the trace power and gives the squared complex Gaussian norm of $\det(M)^j$ on that determinant power by monomial integration. The latter is $\prod_{i=0}^{b-1}(j+i)!/i!$ by orthogonalizing the Gaussian columns. This proves (5).

In the real color basis $\operatorname{tr}\mathsf M_c=w^T C_c w/2$, where $C_c$ is multiplication by $c$ on the site scalars. Write $K$ for the real symmetric positive definite hopping matrix, including any scalar mass in the general version. Undo the D interaction using independent standard real normal variables $\xi_{ax}$:
$$
 e^{-g^2\sum_x|\mu(w_x)|^2/2}
   =\mathbb E_\xi e^{i g\sum_{ax}\xi_{ax}\mu_a(w_x)},\qquad
             R=K+g\sum_{ax}\xi_{ax} T_{ax} .
$$
Here $T_{ax}$ acts at one site by a real skew generator and $\mu_a=i w^\dagger T_a w$. The scalar exponent becomes $-w^\dagger R w$. Its real part remains $-w^\dagger K w$ and $\det R>0$ by real skew symmetry after congruence with $K^{-1/2}$. Absolute integrability against all polynomials justifies the transform. At fixed $\xi$, complex Gaussian integration gives
$$
 \int\!d\mu_{\rm sc}(w)\,e^{-w^\dagger Rw}
              (w^T C_c w/2)^L P(\bar w)
     =\frac{L!}{\det R}\,
            \mathbb E_{\eta}P\!\left(R^{-T} C_c^{1/2}\eta\right),   \tag{6}
$$
where $\eta$ is a standard real normal array. Indeed the complex covariance with $w$ first and $\bar w$ second is $R^{-1}$, so the two outside indices of a contracted quadratic form have covariance $R^{-T}C_c R^{-1}$. Expanding a source exponential in $\bar w$ gives the factorial in (6). The complex formula follows by Gaussian integration with positive Hermitian part, or by holomorphic continuation from Hermitian positive matrices. Absolute bounds in the original integral hold independently of $\xi$.

Every term on the right of (6) after Gaussian averaging is nonnegative by (4). For strictness choose the ball in Yukawa kernel with closure strictly inside $\{c>0\}$. The real profile there can be taken supported a positive distance inside this region in continuum units. For the nearest-neighbor $K$ and the onsite skew term, $R^T$ maps such a profile to one supported in $\{c>0\}$ on sufficiently fine lattices. Thus the profile belongs to the range of $R^{-T} C_c^{1/2}$ and the Gaussian has full support on that range. Positivity at the profile yields strict positivity of (6) on the open set from section 2. With everywhere positive $c$ no support argument is needed. These steps apply also to higher $d$ with a positive mass and the original nearest-neighbor law.

Equations (4)–(6) prove $h_0>0$. The coefficients are real since complex conjugation of the spin matrices is implemented by the real spin structure $J$ on every principal and algebraic spinor, preserving $C,P_\pm$ and the orientation. Conjugating the color factor $i$ changes the sign of $y$ after $w\mapsto\bar w$ in the real color basis. Only even powers occur. That scalar conjugation preserves the kinetic and potential weight and conjugates the meson determinant for real $c$ (it exchanges the two chiral blocks with conjugation and transposes the meson). This proves (1).

## 4. Selecting the response at fixed $y$

Let $Z_\mathcal O(y,t)$ be the full **undivided** numerator. Two colors gives pointwise convergence as $t\downarrow0$:
$$
 t^m Z_\mathcal O(y,t) \ \longrightarrow\
        C_r(1)y^{-4kV}\,2^{rj}\gamma(c)^{rj}
                 \sum_{\ell=0}^{D} h_\ell\,y^{p+2\ell}.           \tag{7}
$$
The displayed $C_r(1)y^{-4kV}$ is independent of $y$. At fixed box the left sides are polynomials of bounded degree in $y$, independent of $t$ as regards the degree bound. Hence convergence on the positive half-line implies convergence of the coefficients by finite interpolation, and (7) holds with every fixed polynomial in $y\partial_y$ applied. At the sufficiently fine cutoffs used here $p\ge0$. Applying the projection of (2) with $\partial_\tau=y\partial_y$ keeps only $\ell=0$.

For the implementation in the original integral replace $y$ by $e^\tau y$, then put $\phi_{\rm old}=e^{-\tau}\phi$. The Jacobian, the scalar determinant word of degree $2fj$, and the two homogeneous scalar energies produce exactly the exponential in (2). No derivative hits the gauge weight or the gluino insertions. At positive $t$ these finite differentiations are justified by Gaussian domination locally in real $\tau$. Thus the projected numerator equals the one with the polynomial insertion (2). Divide by the original vacuum only now. This proves (3). One can also compute the projection recursively on polynomials by applying
$$
              \mathcal L=-2nV-2fj+2B_2+4B_4
                               -2B_2\partial_{B_2}-4B_4\partial_{B_4}
$$
in place of $\partial_\tau$ to the initial polynomial one. This follows by differentiating the dilation including an existing test. The auxiliary variables of (6) need never be sampled or retained.

## 5. A special vanishing at one site

In two colors the fundamental is pseudoreal. Use the invariant antisymmetric two by two tensor to write all $2b$ defining and dual columns as a single array of defining columns $Z$. The kinetic action and D potential have the full $SU(2b)$ flavor symmetry because this identification is a unitary intertwiner. The summed matter and Yukawa action have it as well by the same chiral change of frame with unit character. The factor $T_{r,j}$ is independent of these variables. With just one scalar site selected and no other scalar tests, the holomorphic insertion $\det(\widetilde w w)^j$ is a positive-degree polynomial on a $2$ by $2b$ matrix at that site. For $b=2$ its average over $SU(4)$ is zero. Indeed the average is invariant under right $SL(4,\mathbb C)$ by holomorphy. This group is transitive on full row rank matrices, using two unused rows to correct a determinant, so there are no nonconstant invariants. It follows that the coefficient (5) of Two colors for $f=N$ with the single-site power is **zero for every $y$**. At $N=2$ this is exact already at positive $t$ by the same symmetry. The smeared determinant escapes the argument because several color pairs at different sites can contribute. This explains the scalar test choice in (1). The argument also applies with a scalar energy insertion invariant under this enhanced symmetry in the two-color theory.

[Checks](check_sqcd_response.py) test the skew Gaussian orientation, an interacting zero-space example, the flavor constants and the energy projection. All conclusions are for fixed-cutoff coefficients. No uniform lower bound on $h_0$, and no uniform exceptional-set separation along a continuum flow, follows from this proof.
