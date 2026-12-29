# A determinant insertion paid for by complementary matter modes

We prove an absolute estimate for the **original unmodified** massless-squark Yukawa integrand with a soft mass $t>0$ and no superpotential. The insertion in [the chiral limit](sqcd_pole.md) contains an **unscaled** meson determinant. Estimating it by its scalar degree would lose exactly the pole that matters. The bound here uses the forced complementary spinor slots and holds also near changes of rank of the squark.

## 1. Estimate at arbitrary supported links

Use $SU(N)$, $1\le f<N$ defining pairs, $W=(\mathbb C^N)_{\mathbb R}^{\oplus f}$ with $W_{\mathbb C}$ written as $Q,\widetilde Q=P^\dagger$ as in [Mesons (1)](mesons.md). The two $N$ by $f$ matrices $Q,P$ are independent. Use the gapped original sign kernel of [Regulator](regulator.md) with $g>0$, $y_+=y_-=y>0$, both independent of $t$. In this proof the box, couplings and spin signs are fixed. At a given link configuration suppose the complex defining color block $D_F$ has positive index $\kappa$. Write $\mathcal R$ for any fixed polynomial of **summed gluino rows** with bounded link coefficients and fixed degree. The statement also allows pure principal gluino and gluino auxiliary insertions. It uses no additional original matter-spinor insertion.

Work in the tree frames of [Small mass section 3](higgs_limit.md#3-a-bound-that-keeps-the-broken-fermion-powers). Let $v=(Q,P)$ be the root, $\phi_x=v+\delta_x$ in the corresponding pair coordinates and set
$$
  A=1+\sum_{x}|\delta_x|+
           \sum_{e\ {\rm chord}}|U_e v-v|+|\mu(v)| .
$$
Let $B(v)=\prod_{\ell=1}^{\dim G}(1+\sigma_\ell(v))$ for the **real** singular values of $X\mapsto Xv$. The positive numbers $q_i,p_i$ below denote the ordinary singular values of the root matrices $Q,P$, with zeros included. Let $I_U(\phi;\mathcal R)$ be the complete undivided odd integral at these bosons. There are constants at fixed data such that
$$
 \boxed{\displaystyle
 |I_U(\phi;\mathcal R)|\,\prod_{i=1}^f
                 [(1+q_i)(1+p_i)]^\kappa
                       \ \le\ C A^b B(v)^{4V}.}                    \tag{1}
$$
For negative index take $|\kappa|$ and exchange chiralities. Constants for fixed degree are uniform in the choice of unit insertion rows. The same estimate holds for the integral on any one Grassmann coefficient specified by gluino tests, without using cancellation of outer integrations.

For any sites $x_1,\ldots,x_{|\kappa|}$, repetitions allowed, the left side dominates, up to another fixed polynomial in $A$, the absolute odd coefficient times
$$
                  \prod_j |\det(\widetilde Q_{x_j}Q_{x_j})| .        \tag{2}
$$
Indeed by exterior powers $|\det P_x^\dagger Q_x|\le\prod_i q_i(x)p_i(x)$ and the ordered singular values change by at most a constant times $|\delta_x|$. Thus the tree estimate of Small mass (6)–(7), with its retained Gaussian tails and the root moment tightness, applies to (2) **with exactly the original power** $t^{f^2}$. In particular there is no uniform-integrability assumption about the inverse of a small squark singular value.

## 2. What a forced slot tests

Use $(\eta,L=\eta+\chi)$ variables in the positive-exponent odd integral. The kinetic and algebraic block before $C$ is
$$
                   \begin{pmatrix}D-1&I\\ I&-I\end{pmatrix}.
$$
The negative chiral part of $\ker(1-D_F)$ has dimension at least $\kappa$ by the index identity in [Complement section 4](complement_kernel.md#4-separation-of-scales-and-exact-nullity). Choose orthonormal $a_1,\ldots,a_\kappa$ in it. The conjugate representation has the same property. Use negative chiral orthonormal covectors $\widetilde a_j$ for that representation, written as color rows with a spin index. In notation where the positive and dual copies are expressed in complex color coordinates, the complex **bilinear** metric of $W_{\mathbb C}$ pairs each defining copy with its dual. It is $\operatorname{tr}(\widetilde Q_1 Q_2+\widetilde Q_2 Q_1)$ by the standard unitary splitting of the realification. Tensor products below put the spin index of $a_j,\widetilde a_j$ in the corresponding site-spin coordinate.

Use these $2f\kappa$ orthonormal directions as part of a unitary basis of the original matter $\eta_\psi$ alone. In each such coordinate the only nonzero entry is its cross with $L_\psi$, since $C(D-1)$ is skew and the Yukawa term uses just the summed columns. Integrating them gives the exterior product of the $2f\kappa$ forms
$$
                \langle r, L_\psi\rangle_C=r^T C L_\psi             \tag{3}
$$
with the above color pairing. Here $r$ runs over the copies of $a_j,\widetilde a_j$ in all flavors. Rotate those flavor copies independently to any orthonormal bases. Only a unit phase changes, immaterial to (1). There is no other dependence on those original matter variables. In particular this is a forced occupied slot even at a link with a vanishing Pfaffian.

We need an angle estimate on the selected modes. For any one column $q$ of $Q$ or $P$ let $i_q$ map a spinor to the tensor with the **constant column** $q$ in the tree frames. Then
$$
               \|D_F i_q-i_q D_0\|\le C A ,
                  \qquad \|i_q^\dagger a_j\|\le C A .              \tag{4}
$$
The first estimate holds for each color shift and its adjoint relative to the free signed shift: tree links are identity, and the chord displacements of $q$ are bounded by $A$. Thus the Hermitian Wilson operators have this intertwining error. Use the contour for the sign function on their common spectral bands, inserting the error once between resolvents by the resolvent identity. The same works on adjoints. Since $D_F$ is normal, $D_F^\dagger a_j=a_j$. Therefore $(1-D_0^\dagger)i_q^\dagger a_j$ is bounded as stated and $1-D_0^\dagger$ has a fixed inverse on the finite even AP box. This proves (4). The dual version gives $|\widetilde a_j Q|\le C A$, and also $|P^\dagger a_j|\le C A$, including every site and spin component. This use of a free AP inverse is confined to the **constant root color comparison**, not the interacting links.

## 3. A bounded generator for each large singular direction

Write $Q=\sum_i q_i u_i v_i^\dagger$ with orthonormal columns and similarly $P=\sum_i p_i u'_i(v'_i)^\dagger$. The same letters $Q,P$ in this calculation always denote root matrices. Because $f<N$, both have nontrivial left kernels. The traceless part of $QQ^\dagger-PP^\dagger$ is controlled by $C|\mu(v)|$ by [Mesons (1)](mesons.md). Evaluate the scalar part on a unit vector perpendicular to each of the two ranges. The first gives an upper bound by $C|\mu(v)|$, the second a lower bound by $-C|\mu(v)|$. Consequently, for $\Pi$ the orthogonal projection onto the complement of $\operatorname{ran}Q$, divided by the dimension of that complement,
$$
      {\rm tr}\,\Pi=1,\quad \Pi Q=0,\qquad
                        \|P^\dagger\Pi\|\le C\sqrt{|\mu(v)|}.       \tag{5}
$$
This uses no inverse of a nonzero singular value, even at rank drop.

For every site and spin component write $a$ for the corresponding column of $a_j$. The complex traceless generator
$$
                       X=a u_i^\dagger-(u_i^\dagger a)\Pi
$$
has norm bounded independently of $v$. Its orbit column on the two scalar blocks satisfies
$$
                 (XQ,-P^\dagger X)
                      =(q_i a v_i^\dagger,\,O(A))                  \tag{6}
$$
by (4)–(5). For the corresponding color row $\widetilde a$ of a dual zero mode take
$$
                  X=-u'_i\widetilde a+(\widetilde a u'_i)\Pi .
$$
This gives $(XQ,-P^\dagger X)=(O(A),p_i v'_i\widetilde a+O(A))$. At the actual site both estimates incur at most another $C|\delta_x|$. This is a **linear combination of Lie directions in a fermionic coefficient**, not a noncompact gauge transformation of the real fields.

In the negative-chirality row of the Yukawa exponent the matter coefficient of an $L_\lambda$ test in direction $X$ is precisely $i y(X\phi)^T C P_- L_\psi$ in the real bilinear convention: $Y^-_a=-i\phi^T T_a=i(T_a\phi)^T$. We may use the bounded complex coefficients of $X$ in the orthonormal real Lie basis at each spin and site. Thus for the basis choice (6), or its dual, each forced form $r^T C L_\psi$ of (3) satisfies an identity
$$
          d\,r^T C L_\psi = \partial_\ell S_{\rm odd}+\mathcal E ,
                  \qquad d=q_i\ \text{or}\ p_i .                  \tag{7}
$$
Here $\partial_\ell$ is a left directional derivative in the original **summed gluino** coordinates of bounded norm, using the factor $1/(i y)$. The notation $S_{\rm odd}$ means the spin exponent remaining after integration of the selected matter coordinates. The error $\mathcal E$ is linear in the remaining fermions with row norm at most $C A$. It includes the kinetic derivative in the gluino block. All identities use the same negative spinor chirality as the chosen mode, since $C$ commutes with chirality. For negative index use the opposite chirality and the conjugate orbit calculation, or conjugate the matrices and exchange the defining and dual copies.

## 4. Paying for all slots simultaneously

Use (7) once for each factor with $d\ge1$ inside the remaining finite Berezin integral. Replace the derivative of the exponent times the exponential by the derivative of the exponential. Integrate by parts in $L_\lambda$. Every **unprocessed** forced form depends on $L_\psi$ alone, and is unchanged. Derivatives on a processed error or an original insertion row just give bounded coefficients with polynomial losses in $A$. There is no derivative of the field-dependent singular axes because these are bosonic parameters throughout. The graded signs are those of the left product rule and have modulus one in this estimate. Dividing by $d$ gives a gain $d^{-1}$ for each occurrence. For $d<1$ keep the bounded original row. At the end all remaining inserted rows are bounded by a fixed polynomial in $A$. This argument is valid for coincident slots and when a forced product already vanishes.

Finally use the real singular-axis congruence in [Small mass (6)](higgs_limit.md#3-a-bound-that-keeps-the-broken-fermion-powers) on the remaining **gluino** summed coordinates. It bounds the exterior integral by $C A^b B(v)^{4V}$, since the only discarded coordinates were in the original matter block and the congruence never increases an insertion norm. Each singular value occurs $\kappa$ times in (7) and $\max(1,d)\ge(1+d)/2$. This proves (1). Multiplying by (2) and using the same tree Gaussian, $l$ chord and $V-1$ offset estimates as in Small mass proves the integrated assertion. The factors from the selected directions were gained before the singular-axis congruence, so there is no derivative cost proportional to $B(v)$ a second time.

[The finite tests](check_sqcd_forced.py) check the trace subtraction, angle bound, simultaneous odd substitution and the necessity of including both fundamental and dual columns.
