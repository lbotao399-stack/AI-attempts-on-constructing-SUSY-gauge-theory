# The split normal propagator at finite heavy mass

[The original large-mass projection](principal_spinors.md) has a term $-J_N K$ on the principal spinor. It is singular at fifteen corners for a nonreal normal. With the summed-column prescription of [Unit mass](unit_mass.md) that term becomes an exponentially local kernel. The projected principal and algebraic variables in the SUSY table can be used directly. Here are the covariance, its derivation, and the BV consequences.

## 1. Exact interpolation

Use the data of [Two spinors (1)](principal_spinors.md), including $B,J_N,V_N,\mathcal U,p,\xi,\ell$ and $K=D_0/(1-D_0)$. On the fixed part of the tangent use a common positive Yukawa singular value $b$. This includes $b=1$ in [Unit mass (6)](unit_mass.md). Here $b$ denotes the actual mass, independent of the numerical threshold in that vertex. The nonfixed part of the tangent has no projection onto the observed normal or onto its conjugate since the latter are $H$-fixed. It may have other masses as in [Paired mass](paired_mass.md). Put $P_0=D_0^\dagger D_0$ and
$$
 \begin{split}
  F_b&= b^2(K-b^2 K^{-1})^{-1}\\
     &=-\tfrac{b^2}{2}(D_0-D_0^\dagger)
                         \big(P_0+b^2(I-P_0)\big)^{-1}.
 \end{split}                                                       \tag{1}
$$
For the inverse skew forms in the original light coordinates one has
$$
 \boxed{\displaystyle
 R_{(p,\xi)}
     =\begin{pmatrix}
       K^{-1}+B+J_N F_b&-J_N F_b\\
               -J_N F_b&-B+J_N F_b
       \end{pmatrix}C^{-1}.}                                        \tag{2}
$$
In particular $R_{\ell\ell}=K^{-1}C^{-1}$ and $R_{\ell\xi}=-B C^{-1}$. For each fixed AP box $F_b\to-K$ as $b\to\infty$, giving exactly (2) of Two spinors. At $b=1$,
$$
                         F_1=-(D_0-D_0^\dagger)/2 .                  \tag{3}
$$
In momentum coordinates this is $-i\gamma\cdot\sin p/(2\omega)$. The only propagating pole in (2) at this value is in $K^{-1}$ at the physical origin. The terms with $B$ remain genuine contact terms. The formula needs no choice of a phase of the normal frame.

**Proof.** On the fixed real matter colors first complete the square to $(L,\beta)$ as in Two spinors. Split $L=\mathcal U\ell+\mathcal S l$, where $\mathcal S=P_+S+P_-\bar S$ for the complex isometry $S$ of the fixed tangent from the corresponding fixed gluino colors. After this unitary chiral split the free summed form is $CK$ in both blocks. Complete also the fixed gluino square. In the two summed tangent and gluino coordinates the remaining matrix before $C$ is
$$
                   \begin{pmatrix}K&-i b\Gamma\\-i b\Gamma&K\end{pmatrix}.
$$
The two $-i$ factors and $\Gamma K^{-1}\Gamma=-K^{-1}$ give $K-b^2K^{-1}$ for the tangent Schur complement. Thus $l$ has inverse skew form $S_b C^{-1}$ with $S_b=(K-b^2K^{-1})^{-1}$, independent of $\ell,\beta$. This inversion is only on the **free** AP fixed block. For sites where there is no fixed tangent there is no additional row.

For $B_T=V_N\overline{\mathcal S}$ the auxiliary spinor now has the additional term $-B_T K l$, since
$$
              \xi=-B K\ell-B_T K l+V_N\beta .
$$
As $\overline{\mathcal S},\overline{\mathcal U}$ span the complex fixed space,
$B_T\overline{B_T}^{\,T}=J_N$. Transposition with $C$ and anticommutation with chirality give the additional $\xi\xi$ inverse contraction $J_N K S_b K C^{-1}$. The extra row is absent from $\ell$ and enters $p=\ell-\xi$ with the opposite sign. The identity
$$
                         K S_b K-K=b^2 S_b
$$
then proves (2). Substituting the sign-kernel symbol from Two spinors (4), or using $K^\dagger=-K$, gives the second expression in (1).

For completeness the normalized exterior law of a projected set of odd variables is here specified by its Wick contractions and unit integral. This also defines it when an inverse-contraction matrix loses rank, by polynomial continuation of the moment functional. The heavy Pfaffian does not vanish at finite $b>0$. The construction does not require an inverse of the **projected** matrix to apply the density divergence.

## 2. Uniform locality at finite mass

For $b$ in a compact subinterval of $(0,\infty)$, the denominator in (1) has spectrum between $\min(1,b^2)$ and $\max(1,b^2)$. Thus the free multiplier is analytic in a fixed complex strip of the momentum torus. Its Fourier coefficients have a uniform exponential bound, also after antiperiodic periodization. In particular $a J_N F_b$ tends to zero in operator norm at the continuum scaling of [Principal continuum (1)](principal_continuum.md). This conclusion holds even for the modulated smears of Two spinors (5)–(6). No estimate uniform up to $b=\infty$ follows and (2) describes precisely why.

There is also an exponential bound on the **heavy** inverse on general supported $H$ links with constant Higgs background and singular values in a compact positive interval. Indeed in the real mass basis of [Paired mass section 1](paired_mass.md#1-a-real-pair) use the adjugate of the two-by-two commuting blocks there and
$$
       (D+(1-D)b)^{-1}
          = \big(P+b^2(1-P)\big)^{-1}(D+(1-D)b)^\dagger .
$$
The inverse has a uniform operator norm bound by the spectral interval. The sign kernel has exponential matrix-element bounds uniform in the box by polynomial approximation on the gap band of [Regulator (3)](regulator.md). More explicitly the binomial series of $(H^2)^{-1/2}$ about the upper spectral bound has a geometric operator-norm tail, and a term of order $j$ has range at most $2j$. Conjugating an exponentially bounded matrix by $e^{\delta\,{\rm dist}(x,x_0)}$ changes its operator norm by $O(\delta)$ by row and column sums, uniformly in the center. A Neumann series for the conjugated inverse, with $\delta$ small depending only on the fixed bounds, gives the exponential estimate. The rotations of Paired mass sections 1–2 have bounded logarithms and are exponentials of exponentially bounded matrices. The same conjugation gives their bounds and those of their inverses. These operations preserve the heavy module and the constants do not involve the small eigenvalues of a light gluino. This argument concerns the constant-background blocks. It imposes no gap on an arbitrary fluctuating scalar field.

## 3. Exact source transfer and its limitation

In [Principal BV (1)–(3)](principal_bv.md) use the normalized vertex, replace $A(h)$ by $\Phi_q(h)$ and use (2) here at $b=1$ for $\mathcal G_q$. Then (3) of Principal BV holds with the **same source $S_*$** and these replacements, in the same fixed-chart norms. The phase must be inside the density differential. Equations (1), (2) of that note now describe the projected spinor and ghost sources including all contact signs.

To verify the transfer, the coordinate map, the gauge change (5)–(7) and the opposite-chirality projection of $M_\psi$ are independent of the choice of vertex. The scalar comparison is unchanged. For the odd integral use (5)–(6) of Unit mass with its large factor $s^{4kV}$ taken from the scalars. Every entry of the remaining odd form stays bounded on compact inner charts, so there is no division of a physical spinor. The original projected velocities converge there by (8) of Principal BV. In particular the leading broken link variation is killed by projection and the correction to the gauge ghost is still of order $s^{-2}$. Now apply Paired mass without changing the unbroken principal rows, and integrate the fixed sector as in section 1. The remaining scalar and gauge Jacobians are exactly those of Principal BV. Fixed residual derivatives of the comparisons use the separated cluster estimates of Unit mass. On the outer part of a fixed relative tube all derivatives are polynomially bounded in $s$ and the variables, and the scalar tail in Principal BV section 4 absorbs them. Thus the same rate and the exact finite chain identity hold, including with residual cochains. For a fixed box choosing $b_s=o(s)$ in Unit mass still suffices since the small singular values in (5) there decay and the large ones grow linearly.

On a connected semisimple stabilizer satisfying the common-index hypothesis, the physical conclusion (2) and the neutral weak master equation (4) of [Principal continuum](principal_continuum.md) now apply to the normalized vertex. Use (8) of Paired mass for the empty gauge block, the unchanged summed-field and scalar laws, and the uniform bound in section 2 for the split correction. For the simultaneous gauge sector one can immediately use the pure comparison on link tests. On unbroken spinor words use the **phase-weighted** pure coefficients unless the word vanishes whenever the phase can differ from one. In particular the formula with the phase removed follows in the adjoint index-zero sector of each simple ideal. A nonzero-index Pfaffian with inserted gluinos is a separate matter. See [the charged real-orbit prescription](unit_tuning.md) for a case without that limitation.

[Finite verification](check_unit_spinors.py) starts with both undivided heavy columns and inverts the actual skew matrix before projecting. It includes the nonreal normal of $SO(5)$, other unitary frames, unequal choices of the common mass and the infinite-mass comparison.
