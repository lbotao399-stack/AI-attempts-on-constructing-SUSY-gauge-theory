# Lifting fourteen corners on a topological background

The small-mass **unmodified** SQCD chiral coefficient in [Original chiral limit](sqcd_pole.md) needs a nonvanishing statement for the complementary half-overlap $1-D$ as well as for $D$. Smooth sampling controls the latter by [Minimal kernel](minimal_kernel.md). For the former, smooth sampling alone gives fifteen continuum copies with alternating signs. We show how to remove all the unforced zero modes by a single modulated link perturbation.

## 1. Statement

Let $H=SU(d)$, $d\ge2$, $F$ its complex defining representation, with periodic gauge links and the four AP spin signs. Use the supported sign kernel of [Regulator (2)](regulator.md), on an even $N^4$ mesh of the unit torus, $a=1/N$. Allow any fixed small simultaneous collar positive near identity. Fix a signed fundamental index $\kappa\in\mathbb Z$. There is a nonempty open set of supported links at every sufficiently large even $N$ on which
$$
 \begin{array}{ll}
     \nu_F=\kappa,\qquad
       \dim_{\mathbb C}\ker D_F=|\kappa|,\qquad
       \dim_{\mathbb C}\ker D_{\rm ad}=2d|\kappa|,\\
     \displaystyle\boxed{\dim_{\mathbb C}\ker(1-D_F)=|\kappa|.}
 \end{array}                                                       \tag{1}
$$
The first two kernels have chirality $\operatorname{sgn}\kappa$ when nonempty. The complementary kernel has the opposite chirality. The same applies to $\bar F$. The links can be chosen so that the adjoint-kernel compressions of any prescribed finite list of continuous nonnegative profiles positive on open sets are strictly positive definite when that kernel is nonzero. The profiles can have disjoint supports. No openness across a change of index is needed.

For $\kappa=0$ use the AP identity links. Otherwise put $r=|\kappa|$ and $\sigma=\operatorname{sgn}\kappa$. Use a smooth connection with both minimal kernels on the given bundle by [Minimal kernel sections 1, 4 and 5](minimal_kernel.md#1-smooth-result). The adjoint index is $2d\kappa$ by the trace ratio. At its sampled links $D_F,D_{\rm ad}$ already have the first line of (1), and their next singular values are at least $ca$. Write $f_1,\ldots,f_r$ for an orthonormal basis of the smooth fundamental kernel, all of chirality $\sigma$. In what follows $D=D_F$, $D'=I-D$, and $J_a f(x)=a^2 f(a x)$ in the sampled frames. All norms on lattice sections use counting measure.

## 2. The fifteen low spaces

For $e\in\{0,1\}^4$ choose a unitary spin matrix $R_e$ implementing
$$
 R_e^\dagger\gamma_\mu R_e=(-1)^{e_\mu}\gamma_\mu,
        \qquad R_e^\dagger\Gamma R_e=(-1)^{|e|_1}\Gamma.
$$
For example take ordered products of $\Gamma\gamma_\nu$ for the flipped axes. Write $J_e f(x)=(-1)^{e\cdot x}R_e J_a f(x)$ and $b_e=2|e|_1-1$. Even periods keep the AP signs unchanged. The Wilson numerator $B$ and the half-overlap have the following expansions for every smooth $f$:
$$
 \begin{split}
 B J_e f&= b_e J_e f+aJ_e(\gamma\cdot\nabla f)+O_f(a^2),\\
 D' J_e f&=-\frac{a}{2 b_e}J_e(\gamma\cdot\nabla f)+O_f(a^2)
                                       \qquad(e\ne0),\\
 D' J_0 f&=J_0 f+O_f(a).
 \end{split}                                                       \tag{2}
$$
The adjoints have the reversed first derivative. These formulas follow by covariant Taylor expansion, with $\|(B^\dagger B-b_e^2)J_e f\|=O_f(a^2)$ and uniform gapped functional calculus for the inverse square root. Thus on the span $E_a$ of $J_e f_j$ for $e\ne0$, $D'$ and its adjoint have norms $O(a^2)$. The named basis has Gram matrix tending to identity by summation over the sixteen parity grids, and the span has dimension $15r$.

**Gap to the remaining modes.** The $(15r+1)$st singular value of $D'$ is at least $ca$ on these smooth samples. Here is a proof including exclusion of modes between corners. Write $T_\mu$ for the shifts, $C_\mu=(T_\mu-T_\mu^\dagger)/2$, $S=|B|$ and $V=B S^{-1}$. Smooth plaquettes give $O(a^2)$ norm for all mixed shift commutators, including inverses. The decomposition $B=b_{\rm W}+\sum\gamma_\mu C_\mu$ with self-adjoint scalar Wilson part and skew-adjoint derivative part gives $[B,B^\dagger]=O(a^2)$. Hence $[B,S]=O(a^2)$ and $[V,S]=O(a^2)$ by the fixed gap. Using $\|(V-I)u\|=\|(V^\dagger-I)u\|=2\|D' u\|$,
$$
 \begin{split}
 \Big\|\sum_\mu\gamma_\mu C_\mu u\Big\|
    &=\tfrac12\|(VS-SV^\dagger)u\|
            \le C\big(\|D'u\|+a^2\|u\|\big),\\
 \sum_\mu\|(T_\mu^2-I)u\|^2
    &=4\sum_\mu\|C_\mu u\|^2
            \le C\big(\|D'u\|^2+a^2\|u\|^2\big).
 \end{split}                                                       \tag{3}
$$
The last inequality uses the Clifford cancellation up to commutators.

If the gap were false there would be $15r+1$ orthonormal vectors on a subsequence with $\|D'u\|=o(a)$. Interpolate each separately on the sixteen subgrids of step $2a$ with fixed position parity. In a smooth local frame use value $a^{-2}u$ and continuum Lebesgue volume. By (3) these interpolants are locally bounded in $H^1$, since the two-step parallel transport differs from identity by $O(a)$, and multilinear interpolation has derivative bounded in $L^2$ by the difference quotients. For the piecewise constants the difference from multilinear interpolation is $O(a)$ in $L^2$ by telescoping on the small cubes. A smooth partition in the bundle charts adds $O(a)$ to the raw differences. The transition functions vary by $O(a)$ on a cube. Rellich compactness therefore gives simultaneous strong limits on the sixteen subgrids, with the original AP transitions. The inner product of the limiting tuples is the arithmetic mean of their sixteen $L^2$ inner products.

Take the Walsh transform of each tuple, using $1/16$ times the sum with signs $(-1)^{e\cdot p}$ over parity $p$, and apply $R_e^\dagger$ to the output. This is isometric from the mean norm to the direct sum norm. Its components are precisely the weak readings against $J_e f$ for smooth $f$. The adjoint of (2) first eliminates the component at $e=0$. For every other component test $D'u/a$ against $J_e f$, and use the adjoint consistency. The limiting component is in the distribution kernel of $\gamma\cdot\nabla$ and is smooth by elliptic regularity. Thus $15r+1$ orthonormal vectors would lie in a space of dimension $15r$. This proves the gap.

Let $P$ be the orthogonal projection onto $E_a$, $Q=1-P$. The block $Q D' Q$ on $E_a^\perp$ has a two-sided inverse of norm at most $C/a$. Indeed both off-diagonal blocks are $O(a^2)$ by the estimates on $E_a$. The block diagonal operator differs by $O(a^2)$ in norm and its first block has exactly $15r$ singular values of size $O(a^2)$. Use the proved gap and the singular-value perturbation bound for the other block.

## 3. A transverse gauge variation

Fix a direction $\nu$ and use a smooth adjoint-valued real connection variation $A_\mu$ in a coordinate ball, extended by zero, with $A_\nu=0$. For the link starting at $x$ set
$$
   U_\mu(x;\delta)=\exp\!\big(\delta\,(-1)^{x_\nu}
                                  A_\mu(a x)\big)\,U_\mu(x;0).
                                                                    \tag{4}
$$
Use the frames of the sampled bundle in (4). This left multiplication makes sense on every edge without any global smooth gauge. The perturbation is periodic. First and second derivatives of the Wilson matrix and the sign kernel in $\delta$ are bounded in operator norm uniformly in $a$ for a fixed small interval, by the gap and the bounded variation on each oriented edge. Write a dot for the derivative at zero. The shift variation gives
$$
  \dot B J_e f(x)=(-1)^{e'\cdot x}
       \sum_{\mu\ne\nu}(-1)^{e_\mu}\gamma_\mu R_e
                                J_a(A_\mu f)(x)+O_f(a),\qquad
                     e'=e\mathbin{\oplus}\mathbf e_\nu .           \tag{5}
$$
Indeed the forward and adjoint backward variations have opposite leading signs because the modulation is constant in the shifted direction. The scalar Wilson derivative cancels and the gamma difference adds. The smooth coefficient and the shift of the sampled section cost $O(a)$. This is why varying only the link in the modulated direction would not give (5).

For two distinct or equal nonzero corners $e,l$ test the variation between $J_e f$ and $J_l f'$, with $f,f'$ from the smooth kernel. The Hermitian Wilson matrix is $\mathscr H=\Gamma B$. On each of these test vectors it acts up to $O(a^2)$ by the scalar $\sigma(-1)^{|e|_1} b_e$ or the analogous one for $l$. In the contour formula for the derivative of $\operatorname{sign}\mathscr H$, replace each resolvent on a test vector by the corresponding scalar resolvent. The error in the matrix element is $O(a^2)$ because the contours about the two spectral bands stay a fixed distance away. For equal signs the divided difference of sign is zero. For opposite signs it is $2/(b_e+b_l)$. Since $D'=(1-\Gamma\operatorname{sign}\mathscr H)/2$, the opposite-sign entry of $\dot D'$ is therefore
$$
                  -\langle J_l f',\dot B J_e f\rangle/(b_e+b_l)
                                +O(a^2).                            \tag{6}
$$
By (5) and the parity sum only $l=e'$ survives in the limit. For that $l$ the spin matrix in (5) after testing reduces to $R_l^\dagger R_e\gamma_\mu$. The product $R_l^\dagger R_e$ implements the single flip at $\nu$ and so equals $\Gamma\gamma_\nu$ up to a scalar of modulus one by irreducibility. On the original smooth kernel the resulting three matrices are, up to a common scalar, $\gamma_\nu\gamma_\mu$, $\mu\ne\nu$, restricted to chirality $\sigma$.

**An invertible compression exists.** The $r$-by-$r$ matrix
$$
         H(A)_{ij}
             =\int f_i^\dagger \sum_{\mu\ne\nu}
                                      \gamma_\nu\gamma_\mu A_\mu f_j
                                                                    \tag{7}
$$
is Hermitian since the two skew factors commute. Suppose its maximal rank over the allowed variations is less than $r$ and take a maximizing variation. On the kernel of its matrix the compression of every other variation is zero. Indeed diagonalize the first matrix into an invertible block and a zero block. A nonzero linear term on the latter gives a nonzero Schur complement for small perturbations, increasing rank. Let $f$ be the normalized smooth mode corresponding to a nonzero kernel vector. Then $f(x)^\dagger\gamma_\nu\gamma_\mu X f(x)=0$ pointwise in the ball for every $\mu\ne\nu$ and $X\in\mathfrak{su}(d)$ by real localized variations. The three spin restrictions span the traceless skew-Hermitian two-by-two matrices (they are the three independent Clifford bivectors on a Weyl doublet). In a spin basis write $f=(u,v)$ with color columns. Complex linear combinations of these identities imply that $u v^\dagger$, $v u^\dagger$ and $u u^\dagger-v v^\dagger$ are scalar matrices by the trace pairing with all traceless matrices. A rank-one matrix cannot be a nonzero scalar for $d\ge2$. The first two force one column to vanish and the third forces the other to vanish. Unique continuation of the smooth kernel as in [Minimal kernel section 2](minimal_kernel.md#2-a-pointwise-identity) contradicts the choice of $f$. This proves invertibility for some $A$ **in the chosen ball**. The same $A$ works for every pair in (6), since their matrices differ only by nonzero scalars. The proof uses the defining representation at this point.

## 4. Separation of scales and exact nullity

Choose $\delta=a^{3/2}$. The complement block still has inverse bounded by $C/a$. On $E_a$ the Schur complement of $D'(\delta)$ is
$$
        \delta\,P\dot D'P
              +O\!\left(a^2+\delta^2+
                                      (a^2+\delta)^2/a\right).      \tag{8}
$$
All error terms are $o(\delta)$. The Gram change from the sampled vectors to an orthonormal basis tends to identity. By (5)–(7) the normalized leading block has seven invertible two-corner pairs and a zero block on the one unmatched corner $e=\mathbf e_\nu$, whose mate would have been $0$. Indeed there are seven nonzero even corners, all paired with seven of the eight odd ones. Both matrix directions of each pair are invertible, with the same nonvanishing compression (7) up to scalars. The limiting rank is $14r$. Hence the nullity in (8) is at most $r$, and this is also the nullity of the full $D'(\delta)$.

The topological lower bound is exactly $r$. Along (4) the gap stays open and the index is unchanged. Nonreal points of the overlap circle are paired by chirality, the trace of $\Gamma$ on the full spin space is zero, and the chiral trace at $D=0$ is $\kappa$. Thus the trace on $D=1$ is $-\kappa$. This proves the last part of (1), with the required chirality. Conjugation on the spin representation gives equal chiral multiplicities for $\bar F$. Since $\delta=o(a)$ the original $D_F,D_{\rm ad}$ gap to their next modes is preserved, and their kernels stay of minimal size by their indices. Their spectral projections change by $O(\delta/a)$ by the original gap (apply a resolvent circle to the Hermitian $\Gamma D$). The lower bounds for the compressed profiles from Minimal kernel therefore persist. All plaquettes are still close to identity. Strict positivity of the weight, the positive gaps at this fixed cutoff and local constancy of the index give the open set. This proves (1).

The proof lifts the free extra copies by a microscopic modulation too small to move the physical low spectrum at first order in the spacing. It gives existence on the fluctuating link domain. It gives neither a typical lower bound on the lifted gap nor uniform positive measure for this open set as the cutoff is removed. [The finite check](check_complement_kernel.py) tests the fifteen-corner matrix and its first variation independently.
