# More flavors than colors

In the original soft-mass theory, the chiral gluino insertions must switch handedness after $f=N$. We prove positivity of the first allowed Yukawa coefficient also in this range. The regular part of a massless gluino covariance contributes to the answer even at this first degree. Its sign and a nondegeneracy property on **separated** open regions are essential.

## 1. Result

Use [Two colors](sqcd_two.md) and [Positive scalar response](sqcd_response.md), now with
$$
      f>N,\quad r=N-2,\quad b=f-r>2,\quad
      j\ge1,\quad L=bj,\quad u=0,\quad v=(b-2)j .
$$
Take $\mathcal O=\mathcal D(c)^j\prod_{i=1}^v\mathcal S_-(a'_i)$, with $c,a'_i$ sampled from fixed continuous nonnegative profiles positive on some open set each. They can have mutually disjoint supports. Use the full color sums and $A=F=1$. For all sufficiently fine fixed lattices and each positive $g$, **(1), (2), (3) of Positive scalar response all hold** with these parameters. In particular
$$
   \Delta=4(f-N)+5,\qquad
     \lim_{t\downarrow0}t^{-\Delta}
                  \langle\mathcal E(B_2,B_4)\mathcal O\rangle_t>0
                          \quad\text{for every }y>0.                \tag{1}
$$
Without $\mathcal E$, the coefficient at that power is positive for all sufficiently small $y>0$ at fixed $g$ and nonzero except for finitely many $y>0$. A single-site determinant in this range is identically zero by rank. The specified smeared determinant is meaningful at every fixed $f$ on sufficiently large meshes. No uniformity for increasing $f$ is claimed.

## 2. The exact sign for the remaining gluinos

We give the algebra for residual $SU(d)$ with $b>d$, index $j>0$ and $v=(b-d)j$ negative bilinears. In Two colors $d=2$. The lowest possible power of $y$ is $2L$, since the matter has at least $2L$ positive zero modes. At this degree a nonminimal matter kernel gives zero. Otherwise every matter slot of the interaction must be a positive matter zero mode. The spin polynomial is again $P(\bar w)$, homogeneous of degree $2L$, determined by its values for real $w$. We now prove nonnegativity on the real form even when the adjoint kernel is nonminimal.

Write $\mathcal B$ for the matter zero space of quaternionic dimension $L$, and $A_+,A_-$ for isometries onto the positive and negative adjoint zero spaces of quaternionic dimensions $dj+p,p$. The full positive-chirality adjoint spin space can be much larger. Use
$$
 \begin{split}
    &X:\mathcal B\longrightarrow
              \{\text{positive adjoint spinors}\},\qquad
         X=\left.(w^T T_a)_a\right|_{\mathcal B},\quad X_0=A_+^*X,\\
    &P_{\rm z}=A_+A_+^*+A_-A_-^*,\qquad
       K=(D_{\rm ad}|_{1-P_{\rm z}})^{-1}(1-P_{\rm z})-(1-P_{\rm z}) .
 \end{split}                                                       \tag{2}
$$
The matrix $K$ is zero on the kernel, anticommutes with chirality and has $K^\dagger=-K$, by the circle relation. It is the regular summed covariance before the spin form. $X$ in (2) is **before** compression on its output. If $X_0$ fails to be onto, including $p>v$, set $P(w)=0$. Otherwise take $Z$ an isometry onto $\ker X_0$ and put
$$
           W=[\,A_-,\ K X Z\,],\qquad
           U=\sum_{i=1}^v z_i a'_i P_- .
$$
Then the answer with independent gluino source variables $z_i$ is
$$
  \boxed{\displaystyle
      P(w)=p_{\rm ad}'p_{\rm mat}'\det_{\mathbb H}(X_0 X_0^*)\,
              [z_1\cdots z_v]\det_{\mathbb H}(W^* U W) .}           \tag{3}
$$
The prime has the convention of [Positive scalar response (4)](sqcd_response.md). $W$ has quaternionic domain dimension $p+(L-dj-p)=v$ and values in negative spinors, so the coefficient is precisely the nonnegative mixed determinant of [Chiral sectors (5)](simple_chiral.md). This proves nonnegativity and gives strictness when $X_0$ is onto and every $W^*a'_i W$ is positive definite.

To prove (3), change the principal kernel coordinates to the summed ones on the kernel alone, a shear of determinant one. The algebraic partners there then have only their own free Gaussian. All zero coordinates in what follows are these summed coordinates. The remaining free integrals have positive factors $p'$ with the kernel orientation fixed by a small positive mass on **both** chiralities, as in [Chiral sectors section 2](simple_chiral.md#2-the-mixed-determinant-on-the-kernel). This works in the presence of opposite zero modes as well, since the mass-$\varepsilon$ integral divided by $\varepsilon^{\dim_{\mathbb H}\ker D}$ tends to the same nonzero product of singular values to the power one half.

First take $U$ strictly positive on the negative space. Integrate the negative adjoint kernel. This contributes $\det_{\mathbb H} B_-$ for $B_-=A_-^* U A_-$ and replaces the quadratic source on the complement by
$$
                   U'=U-U A_- B_-^{-1} A_-^* U .
$$
The kinetic complement in principal and algebraic coordinates has diagonal blocks $D,-1$ before $C$. Thus compressing its inverse to the sum gives (2). Adding $U'$ on that sum changes the relative determinant by $\det(1+K U')=1$, since $U'K U'=0$. The Pfaffian ratio is one by continuation from zero. The inverse on the sum becomes $K-K U' K$, by the finite inverse formula with the same nilpotence. In the form before $C$ the cross to the matter kernel is $iX$ and the reverse cross is $iX^*$ for real $w$, keeping $i$ on both sides as in Positive scalar response. Eliminating the kinetic complement therefore supplies on the matter kernel
$$
        X^*(K-K U' K)X=(K X)^* U' (K X)\ge0 .
$$
The sign uses both the vanishing of $X^* K X$ between positive chiralities and anti-Hermiticity. Omitting the algebraic partner would change this computation.

The last two blocks before $C$ are now
$$
             \begin{pmatrix}0&iX_0\\ iX_0^*&(KX)^*U'(KX)\end{pmatrix}.
$$
An unpaired positive adjoint zero forces a zero coefficient. When $X_0$ is onto, regularize the top-left block by $\epsilon I>0$ and eliminate it. The positive product of determinants in the limit is
$$
       \det_{\mathbb H}(X_0X_0^*)\,
             \det_{\mathbb H}(Z^*(KX)^*U'(KX) Z).
$$
Indeed the large $\epsilon^{-1}X_0^*X_0$ on the orthogonal complement of $\ker X_0$ consumes exactly the powers of $\epsilon$ from the upper block. Multiplying by $\det_{\mathbb H} B_-$ gives (3) by the Schur complement of $W^* U W$. All auxiliary positive regularizations can be removed by continuity. Since the original coefficient and the Gram determinant are polynomial in the source strengths, extraction also holds for arbitrary profiles with zeros.

## 3. Making all the compressed profiles positive

We prove the remaining strictness on an open set of actual supported gauge fields for sufficiently fine lattices. Choose the simultaneous smooth minimal connection of [Yukawa kernel](yukawa_kernel.md) for $SU(d)$ with positive defining index $j$ on the unit torus. Then $p=0$. Use smooth continuum zero frames for $\mathcal B,A_+$ in this section. Fix a ball $B$ with closure strictly inside $\{c>0\}$. For each negative test choose a ball $B_i$ with closure inside $\{a'_i>0\}$ and away from $\bar B$, shrinking $B$ as necessary. This is possible for any finite list by first choosing distinct interior points. We show there is a smooth real scalar supported in $B$ with the following two properties. The compression $X_0$ is onto, and
$$
          \psi\in\ker X_0\ \longmapsto\
                     (G_{\rm ad} X\psi)|_{B_i}
                         \quad\text{is injective for every }i .      \tag{4}
$$
Here $G_{\rm ad}$ is the continuum Dirac inverse on the complement of its kernel, extended by zero, and $X$ uses multiplication by the scalar as in (2). Its output on the indicated subspace is orthogonal to all adjoint zero modes. The factor $i$ of the continuum Dirac convention does not affect injectivity.

**Discrete sources in the continuum.** First permit finitely many distinct point sources in $B$, with real scalar coefficients. At the points $x_\ell$ let $X_\ell$ be the value multiplication on the smooth zero frame with the corresponding coefficient. Arrange
$$
      X_0=\sum_\ell A_+(x_\ell)^* X_\ell\ \text{onto},\qquad
                       \bigcap_\ell\ker X_\ell=\{0\}.              \tag{5}
$$
For the first assertion the transitive matrix space of [Yukawa kernel section 4](yukawa_kernel.md#4-repeated-columns-and-the-lattice) gives a surjection since $2bj>2dj$. Smooth test integrals can be approximated by finite sample sums. For the second, the family of all point maps with arbitrary complexified scalar coefficients on $B$ separates the finite-dimensional matter kernel. In fact each nonzero vector has a defining or dual component nonzero somewhere on that ball by unique continuation. Isolate that component with the independent complexified scalar variables. A nonzero color entry in some spin component is detected by a generator and a scalar row, since the defining or dual action has no fixed vectors. Thus finitely many point maps suffice, chosen away from any already selected finite list by continuity. Taking the union of the two sets of points, both rank conditions are nonzero minor conditions in the point coefficients, separately attainable over the complex numbers. Their product is a nonzero polynomial, hence some choice in the real form satisfies both. This gives (5).

For $\psi\in\ker X_0$ the distribution $f_\psi=\sum_\ell \delta_{x_\ell} X_\ell\psi$ is orthogonal to the adjoint kernel. Thus $D_{\rm ad}^{\rm cont}G_{\rm ad} f_\psi=f_\psi$. The section $G_{\rm ad} f_\psi$ is smooth and Dirac harmonic off the points and locally integrable across them by the $O(|x-y|^{-3})$ kernel estimate of [Minimal kernel (3)](minimal_kernel.md). If it vanishes on one $B_i$, unique continuation on the connected punctured torus gives zero off all points. By local integrability it is then the zero distribution, so all $X_\ell\psi$ vanish. Equation (5) forces $\psi=0$. This proves (4) for the point sources.

**Smooth and lattice sources.** Replace each point by a smooth normalized bump times its coefficient in a local real frame. On the closures of the $B_i$ the reduced inverse kernel is smooth in both variables for these source locations. Thus the output matrices converge in $L^2(B_i)$ to those just used as the bumps shrink. The compressed zero-space matrices converge too. Surjectivity is open, and the kernels of the compressed matrices then converge as subspaces. Hence (4) holds for fixed sufficiently narrow smooth bumps. Keep these bumps fixed when sampling.

At spacing $a$ sample the smooth connection and include the $O(a^{3/2})$ modulation of [Complement](complement_kernel.md). Let $J_a$ be $a^2$ times site evaluation on smooth spinors. The smooth zero frames are approximated in norm by lattice zero frames, and the regular inverses of $(2i/a)D_{\rm ad}$ are uniformly bounded on the complement of its zero modes by [Minimal kernel (7)](minimal_kernel.md) and the small displacement. For every smooth section $f$ one has
$$
               \frac{a}{2i} K J_a f=J_a G_{\rm ad} f+o(1)
                          \quad\text{in lattice norm}.              \tag{6}
$$
Indeed apply $(2i/a)D_{\rm ad}$ to $J_a G_{\rm ad}f$ and use consistency on this smooth section. The displacement costs $O(a^{1/2})$ after division by $a$. The result is the sampled $f$ minus its smooth zero-space projection up to $o(1)$, which agrees with the lattice complement of $J_a f$ up to $o(1)$. The lattice kernel component of $J_aG_{\rm ad}f$ tends to zero. Apply the bounded inverse on the complement. The subtraction in (2) multiplied by $a/(2i)$ costs $O(a)$. This proves (6), also for inputs differing by $o(1)$ in norm. In particular it applies to the columns $X$ made with the sampled smooth scalar and the actual matter zero frames.

Now $X_0$ remains onto, the subspace $\ker X_0$ converges in these coordinates, and every $W^*a'_i W$ rescaled by $a^2/4$ has a strictly positive definite limit by (4) and (6). This gives strictness at the sampled fields and on an open set at each sufficiently fine spacing. No inverse of the complementary matrix $1-D_{\rm ad}$ and no assumption of minimality for its kernel are needed. The reduced determinant of the **broken** colors is strictly positive there by Complement.

## 4. Finishing the integration

Apply [Positive scalar response sections 3–4](sqcd_response.md) with the polynomial (3). Their scalar calculation uses only its degree $2L$, reality and nonnegativity on real profiles, the two special unitary flavor symmetries, and strictness for a real profile supported in the interior of $\{c>0\}$. All are proved above. In particular the source profile constructed using (5) is an existence witness inside the real Gaussian range in (6) of Positive scalar response. The observable still uses the original prescribed $c$. The factor $(bj)!\prod_{i=0}^{b-1}i!/(j+i)!$ is positive for every $b$, and the energy projection uses the same upper bound $6V$ in the residual two-color theory. This proves (1) and the ordinary generic assertion. The constants, degree and scale at which the proof applies can all depend on the chosen flavor and index data.

The [matrix checks](check_sqcd_excess.py) test (3) with surplus zero pairs, independent negative profiles, auxiliary fields and a rank-deficient case. They do not test the unique continuation step.
