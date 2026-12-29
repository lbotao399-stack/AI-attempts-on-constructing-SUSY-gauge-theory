# The two color directions left by a nonzero index

Use the lattice and action of [Small mass](higgs_limit.md) for $SU(N)$ with any $f\ge1$ defining pairs, including $N=2$. Keep the box, collar and positive couplings fixed. Take the simultaneous cap of [Common index](common_index.md) and $\mathcal W=0$. Here $\kappa$ denotes the defining overlap index. The nonzero sectors have a **different allowed escape dimension** when there are at least $N-1$ flavors. We first bound it, including uniform integrability at changes of rank. [Reduction to two colors](sqcd_two.md) computes the corresponding coefficient.

## 1. Bound

Use tree coordinates with root $v=(Q,P)$, $P=\widetilde Q^\dagger$, as in [Forced slots](sqcd_forced.md). Put
$$
 \begin{gathered}
       r=\min(f,N-2),\qquad m_a=a(2f-a),\quad 0\le a\le r,\\
       m_{\rm vac}=\begin{cases}
               f^2,& f<N,\\
               2Nf-N^2+1,& f\ge N.
            \end{cases}
 \end{gathered}
$$
Use the original mass parameter $t$ multiplying the squared norm. Fix an undivided spin coefficient with bounded insertion rows and a bounded gauge test. The following bounds apply to integrals restricted to $\kappa\ne0$, taking the **absolute value after the odd integral and before integrating any bosons**.

1. The integral is $O(t^{-m_r})$. One can include any fixed polynomial in the scaled squarks $\sqrt t\,\phi_x$. One can also include fixed powers of the kinetic and D energies.
2. With only gluino rows inserted, in a sector $|\kappa|=j>0$ one may additionally multiply by $j$ unscaled determinants
$$
             \mathcal D(c)=\det\nolimits_f
                     \left(\sum_x c_x\widetilde Q_x Q_x\right)       \tag{1}
$$
with arbitrary fixed weights, different at each occurrence. This includes absolute values of their conjugates. A single-site determinant is identically zero for $f>N$. The multi-site prescription can have higher rank.
3. With the factor $t^{m_r}$, the weight is tight on bounded tree offsets, chord displacements and moments. The scaled root $\sqrt t\,v$ has limiting support on the D-flat locus of **exact joint rank $r$**, in the sense of exhaustion by patches there. For $r=0$ the unscaled root itself has Gaussian tails and one can set $t=0$ in the sector by domination.

Thus division by the ordinary vacuum gives the upper scale $O(t^\Delta)$ with
$$
         \Delta=m_{\rm vac}-m_r
            =\begin{cases}
                 0,& f\le N-2,\\
                 1,& f=N-1,\\
                 4(f-N)+5,& f\ge N .
              \end{cases}                                         \tag{2}
$$
This applies also to a full integral if an exact selection rule first confines it to the indicated sector. It does not estimate the total variation of that same insertion **off** the required sector. The scale is an upper estimate. Extra spin zeros or cancellations may lower a coefficient.

## 2. Near parallelism and an index obstruction

Let $Z=[Q,P]$ be the $N$ by $2f$ matrix of root columns, and $\lambda_b(Z)$ its decreasing singular values, continued by zero. In tree gauge put $L=\sum_{\rm chords}\|(U_e-1)Z\|$. If $\lambda_{N-1}(Z)>0$, the first $N-1$ left singular vectors $u_i$ satisfy
$$
             \|(U_e-1)u_i\|\le L/\lambda_{N-1}(Z)
$$
for every link. Since $U_e$ is special unitary, the last orthonormal column is determined by these $N-1$ columns by the conjugate exterior power with a fixed volume form. Its displacement is at most the sum of theirs. A sufficiently small maximum link distance from identity implies zero index by the free gap and continuity. Hence **throughout a nonzero sector**
$$
                    \lambda_{N-1}(Z)\le C L .                      \tag{3}
$$
All constants can depend on the box. For $f<N$, $QQ^\dagger-PP^\dagger$ is controlled in norm by the traceless part by testing the two left kernels, as in Forced slots (5). For $f\ge N$ test on a last left singular vector of $Z$. There both positive quadratic forms are at most $CL^2$. This proves in all cases
$$
       \|QQ^\dagger-PP^\dagger\|\le C(|\mu(v)|+L^2),
        \qquad \lambda_{r+1}(Z)^2\le C(|\mu(v)|+L^2).              \tag{4}
$$
For the second inequality when $f<N-2$, use $ZZ^\dagger\le 2 QQ^\dagger+C|\mu(v)|I$ and $\mathrm{rank}\,Q\le f$.

For the estimate with (1) the proof of [Forced slots (1)](sqcd_forced.md) goes through with all $f$ singular directions, including right kernel directions with zero values. When $f\ge N$ use the projection onto a last left singular line of $Z$ as $\Pi$ there. Then $\operatorname{tr}\Pi=1$ and **both** $\|\Pi Q\|,\|P^\dagger\Pi\|\le CL$. The added traceless correction in (6) of Forced slots has bounded coefficients, so its two errors are covered by the existing polynomial. For (1) stack the matrices $Q_x$ vertically, and likewise $P_x$ in the tree frame. The stacked $Q$ has singular values bounded above by $\sqrt V\,q_i+(\sum_x|\delta_x|^2)^{1/2}$ by comparing with the repeated root. Apply the same argument to $P$ and take the $f$th exterior power of the product with the middle diagonal weights. It follows that each $|\mathcal D(c)|$ costs at most a polynomial in the offsets times $\prod_{i=1}^f(1+q_i)(1+p_i)$. The $j$ factors are paid by the $2fj$ forced slots.

Reserve a fixed fraction of the energy before applying [Small mass (6)–(7)](higgs_limit.md). By (4) one may now retain a Gaussian in $\lambda_{r+1}(Z)$ after cancelling all $B(v)$ powers. Thus it suffices to prove the root assertions with the density
$$
       \exp[-ct\|v\|^2-c|\mu(v)|^2-c\lambda_{r+1}(Z)^2]\,dv
                                                                    \tag{5}
$$
for arbitrary fixed $c>0$. Polynomial tails are covered by reducing $c$. All estimates use only compact gauge changes and the gap in finite volume. No smooth interpolation of a fluctuating link field is needed.

## 3. A finite-dimensional rank estimate

In fact take any $0\le r\le\min(f,N-2)$. We prove that the integral of (5) with $t=0$ on $\|v\|\le R$ is bounded by $C(1+R)^{2m_r}$, together with concentration on the indicated stratum after scaling. Use induction on $r$. For $r=0$ the singular value in (5) controls the whole norm. For $r>0$ use dyadic annuli, writing $v=R u$, $1/2\le\|u\|\le1$, $R\ge1$. Off a neighborhood of
$$
          \mu(u)=0,\qquad \mathrm{rank}\, Z(u)\le r
$$
the integral decays exponentially in $R^2$ up to a fixed polynomial. At a point of this set, rank $a$ with $1\le a\le r$, the two Gram matrices are equal since the ranges miss a common line. Their common rank is $a$. Put $d=N-a$.

Use as coordinates the large $a$-plane of $Q Q^\dagger$ at $u$ and a smooth local unitary frame there and in its orthogonal complement. In that frame the upper $a$ rows of $Q,P$ are full row rank matrices $A,B$. Complete their row frames separately on the right, so that in the two resulting flavor bases the matrices have the form
$$
          Q=\begin{pmatrix} H&0\\0&C\end{pmatrix},\qquad
          P=\begin{pmatrix} K&0\\D&F\end{pmatrix},\qquad
          H=(AA^\dagger)^{1/2},\quad K=(BB^\dagger)^{1/2}.         \tag{6}
$$
The bottom-left zero of $Q$ follows from spectral orthogonality. Here $C,F$ have size $d$ by $f-a$. The inverse map uses the plane, $A,B$ and the three bottom blocks. It is smooth, and recovers the same large plane on a sufficiently small patch. Keep $A$ and the row isometry $K^{-1}B$. Replace $K,D$ by
$$
     J=H^2-K^2-\tfrac1d\operatorname{tr}(CC^\dagger-FF^\dagger-
                      DD^\dagger)I_a,\qquad Y=DK .
$$
At the base $D=C=F=0$, the two diagonal derivatives are the invertible Hermitian map $-\{K,\cdot\}$ and right multiplication by $K$. This is a change of variables with bounded volume factors after shrinking the patch. There are $k_a=a^2+2ad$ real coordinates $(J,Y)$.

The moment norm is equivalent to the norm of the traceless part of $QQ^\dagger-PP^\dagger$. It controls $J,Y$ and the traceless part of the lower diagonal block. Since $\|D\|\le C_1\|Y\|$, it follows on this patch that
$$
    |\mu(u)|^2\ge c_1\big(|J|^2+|Y|^2+|\mu_d(C,F)|^2\big),
      \qquad
    \lambda_{r+1}(Z(u))\ge\lambda_{r-a+1}([C,F]).                 \tag{7}
$$
Here $\mu_d$ is the moment for $SU(d)$ with $f-a$ pairs. For the second inequality, discard the $a$ columns containing $K,D$, and use the block diagonal matrix with $H$ separated above the small singular values. These estimates are uniform through collisions among the large singular values.

In a compact subpatch with $\|(C,F)\|\le\epsilon$ integrate the $k_a$ real coordinates against the Gaussian at scale $R^{-2}$, and rescale $(C,F)$ back up by $R$. With $n=2N f$, $n'=2d(f-a)$ the result is bounded by
$$
       C_2 R^{2n-2k_a-2n'} (1+\epsilon R)^{2m'_{r-a}},
       \qquad m'_{r-a}=(r-a)(2(f-a)-(r-a)).                       \tag{8}
$$
Indeed the remaining integral is bounded by the induction hypothesis since the residual cutoff index is $r-a\le d-2$. At $f=a$ the bottom integral is over a point. The power $n-k_a-n'=m_a$ and $m_a+m'_{r-a}=m_r$. A finite covering gives the claimed annular estimate. Summation gives the ball bound since $m_r>0$.

For $a<r$, $m'_{r-a}>0$, so (8) divided by $R^{2m_r}$ can be made arbitrarily small in the limit by shrinking $\epsilon$ in the patch, keeping the other patch bounds fixed. More formally every subsequential weak limit on a compact rescaled annulus assigns mass zero to the rank-$a$ set in the interior of each such chart, by the open-set inequality for these shrinking neighborhoods. Take a countable cover. This excludes all lower ranks. The ball bound excludes mass near zero after multiplying (5) by $t^{m_r}$ and scaling by $\sqrt t$ for $r>0$. At infinity retain the Gaussian in that scaling. These arguments prove the stated tightness, including after inserting the allowed polynomials. In a compact chart of surviving rank $r$, the unscaled residual blocks $R(C,F)$ and the moment variables $R^2(J,Y)$ have Gaussian tails by (7).

[Checks](check_sqcd_rank.py) test the power identities, the special unitary column estimate, the bottom-block bound and the polarised determinant bound.
