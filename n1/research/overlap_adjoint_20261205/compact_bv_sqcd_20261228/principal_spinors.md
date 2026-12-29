# The two spinors above the principal quotient

At a complex principal point the scalar normal is complex and need not be a real coordinate summand of $W_{\mathbb C}$. This has an observable effect on microscopic sources. We compute all the light fermion correlations in [the unpinned limit](principal_filter.md) before identifying the SUSY ghosts. In particular the summed spinor has the ordinary massless propagator, while a principal projection can see **fifteen additional cones**.

## 1. Normal fields

Use [Principal orbits](principal_orbits.md) and the common stabilizer $H$. On a patch of the principal quotient choose a representative $q$ with stabilizer $H$ and a complex isometry $U:\mathbb C^m\to N_q$ onto the normal. Its image lies in the complexification of the real fixed space $F=W^H$. Use real orthonormal coordinates there, of dimension $m+a_0$ where $a_0=\dim\mathfrak m^H$. Set
$$
 \mathcal U=P_+U+P_-\bar U,\quad V_N=\mathcal U^\dagger,\qquad
 B=V_N V_N^T=P_+\overline{U^T U}+P_- U^T U,\qquad
 J_N=I-B\bar B .                                                   \tag{1}
$$
The matrices are repeated at every site. Here $B$ is a **normal Gram matrix**, not the modified vertex. Put $p=V_N\psi$, $\xi=V_N\chi_\psi$ on the fixed space after moving to the scalar frames, and $\ell=p+\xi$. In the limiting fixed sector the vertex uses the unmodified sum in both [Principal filter (4)](principal_filter.md) and [the original theory](principal_orbits.md). Write $D_0$ for the free AP sign kernel and
$$
                 K=D_0(1-D_0)^{-1}.
$$
Both $K$ and $K^{-1}$ exist on the finite even AP lattice. Chirality anticommutes with $K$. In formulas below spin matrices include the identity on all remaining coordinates.

Use inverse skew matrices $R$ to specify an odd Gaussian law, so that the normalized contraction in the positive exponent convention is $\langle f_i f_j\rangle=R_{ji}$. The limiting inverse skew matrix of **the original projected coordinates** is
$$
 \begin{split}
 R_{(p,\xi)}
     &=\begin{pmatrix}
           K^{-1}+B-J_N K & J_N K\\
           J_N K          &-B-J_N K
          \end{pmatrix} C^{-1},\\
 R_{(\ell,\xi)}
     &=\begin{pmatrix}
             K^{-1}&-B\\
             -B&-B-J_N K
        \end{pmatrix} C^{-1}.                                      \tag{2}
 \end{split}
$$
These normalized laws are independent of the limiting $H$ fields. The matrix $B$ can depend on the moduli. No conditioning on a nonzero interacting Pfaffian is necessary.

**Proof.** In the fixed space use $L=\psi+\chi_\psi$ as a coordinate in place of $\psi$. Completing the odd square in the free exponent gives independent skew forms
$$
                    C K \ \text{on }L,\qquad
          C(D_0-1)\ \text{on }\beta=\chi_\psi+K L .
$$
For instance in $(L,\chi_\psi)$ the two diagonal blocks are $CD_0,C(D_0-1)$ and the two cross blocks $-CD_0$. The triangular change has determinant one. The heavy gluino saturation in [Small mass (10)](higgs_limit.md#5-chiral-saturation-and-sign-at-complex-d-flat-backgrounds) exhausts the tangent components of $L$ in its chiral frame. Hence put $L=\mathcal U\ell$ inside the surviving exponent and all inserted rows after extracting that factor. This is valid also with ordered insertions of the original $\psi,\chi_\psi$. The scaled heavy gluino still occurs only in the saturating term, so an extra summed tangent coordinate in an insertion gives zero. Now
$$
   \mathcal U^T C K\mathcal U=C K,\qquad
   \xi=- B K\ell+ V_N\beta,\qquad
   R_{V_N\beta}=-(B+K) C^{-1}.
$$
These identities use $K\mathcal U=\overline{\mathcal U}K$ and $V_N\overline{V_N}^T=I$. Also $B K B=B\bar B K$ and $K^T=C K C^{-1}$. The last two lines give exactly (2). The phase and normalization of the resulting marginal are those computed by saturation, including $\widetilde p_0^{2a_0}$ in the projected vertex. This calculation does not perform a chiral change directly on $CD_0$.

The matrix $B$ is complex symmetric and the two chiral blocks are conjugate contractions, so $0\le J_N\le I$. One may take a Takagi basis of $U^T U$ at any single $q$. This is a unitary normal change with chiral conjugate on the other half, and in that basis $B$ becomes real diagonal, $B_{ii}=b_i\in[0,1]$, $J_{N,ii}=1-b_i^2$ on each chirality. In particular $B+K$ is invertible there since $K$ is skew-Hermitian, invertible and color blind. Thus (2) is nondegenerate even at $b_i=0$ at fixed AP box. All estimates on the contractions can equally be made using (1), without differentiating a choice of Takagi basis.

## 2. A criterion independent of charts

The nonzero eigenvalues of $J_N$ measure the failure of the normal to be closed under conjugation:
$$
         J_N = V_N(I-\overline{\mathcal U}\,\overline{\mathcal U}^{\,\dagger})
                                                    V_N^\dagger .
                                                                    \tag{3}
$$
In particular $J_N=0$ exactly when $N_q=\bar N_q$, or equivalently when the complex orbit tangent $\mathfrak g_{\mathbb C}q$ is closed under conjugation. The row $(1,1)$ is the kernel of the **spinor-pair factor** of the $J_N K$ terms, which have block matrix $-\big(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\big)$. For a linear combination $\alpha p+\beta\xi$ its mixed propagation with every projected component is free of these terms if and only if $(\alpha-\beta)J_N=0$ for spin-preserving color coefficients. In particular the full summed field works in every chart. The remaining $B$ terms in (2) are on-site contacts.

For an example take $SO(5)$ on two real vector columns, $q=(e_1,i e_2)$. Its moment vanishes, $H=SO(3)$ and the fixed part of the complex tangent is generated by $(e_2,-i e_1)$, up to a sign. The fixed part of $E$ has complex dimension four. In the normal one can take $(e_1,0),(0,e_2),(e_2,i e_1)/\sqrt2$. In this basis $(b_1,b_2,b_3)=(1,1,0)$. A neutral principal field has a full extra contribution although there is no such effect for the first two. The inequality $J_N\ne0$ holds on a neighborhood of this point in the principal quotient. In contrast for one adjoint of a connected compact semisimple group the real and imaginary parts of $q$ commute by the moment equation. They lie in a common Cartan, the regular normal is its complexification and $J_N=0$.

## 3. Exact symbols and limits

Write $s_\mu(p)=\sin p_\mu$, $b(p)=-1+\sum_\mu(1-\cos p_\mu)$ and $\omega=\sqrt{b^2+s^2}$. Away from sine zeros
$$
           K(p)=\frac{i\gamma\cdot s}{\omega-b},\qquad
           K(p)^{-1}=\frac{-i\gamma\cdot s}{\omega+b}.              \tag{4}
$$
This follows by multiplying $D_0=(1+(b+i\gamma\cdot s)/\omega)/2$ by $(1-D_0)^{-1}$. Near the origin $K^{-1}=-2i\gamma\cdot p/|p|^2+O(|p|)$ and $K=O(|p|)$. For $\epsilon\in\{0,1\}^4\setminus\{0\}$ put $c_\epsilon=2|\epsilon|_1-1>0$ and $\gamma_\mu^\epsilon=(-1)^{\epsilon_\mu}\gamma_\mu$. Then
$$
   K(\pi\epsilon+p)=2 c_\epsilon\,i\gamma^\epsilon\!\cdot p/|p|^2+O(|p|),
            \qquad K(\pi\epsilon+p)^{-1}=O(|p|).                   \tag{5}
$$
Indeed $\omega-b=s^2/(\omega+b)$ at these corners. Hence smooth unmodulated principal smears have the free limit, but after multiplication of each field by $(-1)^{\epsilon\cdot x}$ the $pp$ entry has the further continuum inverse skew kernel
$$
          -2 c_\epsilon J_N\,
                 \frac{i\gamma^\epsilon\!\cdot p}{|p|^2} C^{-1}.    \tag{6}
$$
The $\xi\xi$ entry has the same additional kernel and $p\xi$ its negative. A staggered test does not restore any such contribution to $\ell\ell$. These are statements about the projected charged-field integrand and its ordered contractions, with no assertion of an additional physical supermultiplet.

For a precise limiting argument let $a\downarrow0$, even side $n$ with $\ell_{\rm box}=na\to\infty$ and use smooth compactly supported test spinors on the interior of the growing box. Use $a^4$ Riemann sums, engineering rescaling $a^{-3/2}$ for a spinor and either the unmodulated sampling or a fixed sign modulation above. The effective inverse skew multiplier is $a R$ at the dimensionless momentum. A sign modulation permutes the AP momenta because $n$ is even. Split the momenta into the sixteen cubes about sine zeros, taking periodic representatives. In each cube at offset $a p$ the norm of $a R$ is bounded by $C(a+|p|^{-1})$ by (4), uniformly in the scalar frame. The normalized physical grid sum of $|p|^{-1}$ on $|p|<r$ is at most $C r^3$ by shell count, including the half mesh. The sampled transforms at offset $p$ obey every fixed inverse-polynomial bound by summation by parts, uniformly under periodic identification of the grid. Thus all cubes away from the selected one vanish in the limit, and unequal modulations have zero mixed limit. The tail in the selected cube is uniformly small. Ordinary Riemann convergence off zero proves (6) and the ordinary limit from (4). The same argument permits finitely many lattice differences approximating derivatives **of the demodulated field**.

Finite ordered products of separately smeared linear fields follow by Wick expansion. Uniformity in $B,J_N$ permits integration over the normalized moduli measure, which can give a mixture for staggered tests. For unmodulated physical smears the limit is independent of the moduli. This reasoning does not drop short-distance terms in unsmeared products. The same-site contacts and the extra corners of the split rows in (2) are relevant there.

[The numerical replay](check_principal_spinors.py) tests the two-row Schur calculation, arbitrary unitary frames and all corners. [The moving-frame source limit](principal_bv.md) keeps these very same principal projections in the SUSY transformations.
