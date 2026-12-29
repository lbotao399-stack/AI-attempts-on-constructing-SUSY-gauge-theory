# A massive broken pair, including its phase

There is a special value of the Yukawa singular value at which the **summed-column** overlap regulator itself has no heavy modulus determinant. This note gives the Pfaffian formula on arbitrary supported links of the stabilizer, including topological zero modes. The phase is essential in applying this observation to complex backgrounds.

## 1. A real pair

Let $D$ be any half-overlap in a real orthogonal module $A$ with the orientation and even AP lattice of [Regulator](regulator.md). Put $P=D^\dagger D$, so
$$
   D+D^\dagger=2P,\qquad (1-D)^\dagger(1-D)=I-P .
$$
Let $b$ be any real positive symmetric operator on $A$ commuting with the gauge representation. Extend it to spins and sites by the identity. Use two identical copies of this principal spinor and their two independent algebraic partners. On the summed columns add the symmetric positive-chirality mass matrix
$$
                -i\begin{pmatrix}0&b\\ b&0\end{pmatrix}             \tag{1}
$$
and its conjugate on the negative chirality, in the exponent $\tfrac12 L^T C\mathscr B_\Gamma L$. The oriented integral on this pair is exactly
$$
 \boxed{\quad
            \det\big(D+(1-D)b\big)
                =\det\big(P+b^2(I-P)\big)^{1/2}>0 .
       \quad}                                                       \tag{2}
$$
The determinants on the right use **one** copy of $A$. In particular at $b=I$ the integral is one for every link and every index. The scale $1$ uses the half-normalization and unit algebraic coefficient of this regulator.

For a single copy with real mass $b$ the full matrix before $C$ on $(\eta,\chi)$ is
$$
              \begin{pmatrix}D+b&b\\ b&b-I\end{pmatrix}.
$$
Commuting blocks give the determinant of $-(D+(1-D)b)$. The minus has no effect on the even size, and $\det C=1$. Its singular-value calculation uses $(D^\dagger(1-D)+(1-D^\dagger)D)=0$, proving invertibility and the absolute value in (2). At $b=I$ the cross-block Pfaffian is $\det C$ with reordering sign $(-1)^{4rV(4rV-1)/2}=1$ for $r=\dim A$. Continuity in the positive symmetric commuting cone gives the positive root everywhere. To pass to (1) use the constant real orthogonal diagonalization of the two copies, then opposite chiral rotations of phases $\pm\pi/4$ on the two summed columns. These rotations preserve the free kinetic and algebraic forms and their determinant factors cancel, by the calculation in section 2. Thus (1) gives the product of two equal positive roots as claimed. The calculation works also at a singular $D$ or $1-D$.

**The heavy limit in the original model.** For $b=\lambda b_0$ with $b_0>0$ fixed, divide (2) by $(\det_A b)^{4V}$. The answer is
$$
          \det\big(I-P+b^{-2}P\big)^{1/2}
            \ \longrightarrow\ \widetilde p_A^2 .                  \tag{3}
$$
On an eigenvector with $D=1$ there is a factor $\lambda^{-1}$ per complex dimension on the left. At $b=I$ there is no exceptional subspace. Thus sending mass to infinity at fixed lattice and choosing the unit mass are sharply different even with the same original summed leg.

## 2. Change of chiral frame

Let $U$ be any site-independent unitary operator on the complexification of a real matter block, commuting with the full compact stabilizer. Set
$$
      Z_\pm(D)=\ker D\cap\ker(\Gamma\mp I),\qquad
      \chi_D(U)=\frac{\det_{Z_+(D)}U}{\det_{Z_-(D)}U}.               \tag{4}
$$
The determinant on zero dimension is one. If a skew form with free principal and algebraic exponents is changed **only by substituting**
$L\mapsto(P_+U+P_-\bar U)L$ in its extra interactions, the new undivided integral equals $\chi_D(U)$ times the old one, with any old sources transformed by the full lift if present. We specify the source rule because a substitution only on $L$ does not determine the two principal and auxiliary contacts separately.

Take an anti-Hermitian logarithm $T$ of $U$ in the commutant by spectral calculus, and split $T=V+A$, $V$ real skew and $A$ imaginary symmetric. On doubled variables use
$$
  \mathcal T=V+A
        \begin{pmatrix}\Gamma(1-D)&\Gamma\\ \Gamma D&0\end{pmatrix}.
$$
By [Axial Ward (2)](axial_ward.md#1-one-generator-and-its-localization) this annihilates the free exponent and the summed row after exponentiation is the prescribed one. The lift on the full two columns is $e^{\mathcal T}$, including any additional sources on those columns. The Pfaffian of the congruence gains **plus** $\det e^{\mathcal T}$. Equivalently the ordered top coefficient of a polynomial evaluated at $e^{\mathcal T}\Psi$ gains this determinant. Its logarithm is
$$
              \operatorname{Tr}A\Gamma(1-D)
                 =\operatorname{Tr}T\Gamma(1-D)
                 =\operatorname{Tr}_{Z_+}T-\operatorname{Tr}_{Z_-}T .
$$
For the first equality the omitted $V$ term vanishes by skew transposition on color and the $C,\Gamma$ transpose identities: transposition exchanges $\Gamma(1-D)$ with $(1-D)\Gamma$ up to conjugation by $C$, and $V$ commutes with both. For the second, $D$ is normal with $\Gamma D=D^\dagger\Gamma$. The nonreal eigenvalues contribute zero diagonal trace, the eigenvalue $1$ is killed and the zero eigenspace is chiral. This proves (4) and independence of the branch for the determinant. The full lift can depend on the branch off the summed rows. On real orthogonal intertwining changes the determinant in (4) is one because the two chiral zero spaces separately have the commuting quaternionic structure of the real Wilson problem. Equivalently conjugate eigenvalues occur in pairs and the real $-1$ multiplicities are even.

This argument proves equality of undivided polynomials as integrals and never divides by a zero-mode Pfaffian. In particular for a scalar $U=e^{i\vartheta}$ the character is $e^{i\vartheta\nu_A}$ with $\nu_A=\operatorname{Tr}\Gamma(1-D)$. This sign is for a substitution **inside** the integrand. The inverse change of integration variables in a Ward identity uses the reciprocal.

## 3. The D-flat mass at a principal point

Let $q\in\mathcal C_*$ in [Principal orbits](principal_orbits.md), $H=G_q$, $A=\mathfrak m=\mathfrak g\ominus\mathfrak h$, $L_q X=Xq$. Use $y_+>0$, $y_-=y_+$ in the original SQCD normalization. Define
$$
        B_q=(L_q^*L_q)^{1/2},\qquad S_q=L_q B_q^{-1}.
$$
The Gram is real, positive on $\mathfrak m$, and intertwines $H$. $S_q$ is a complex isometric intertwiner from $\mathfrak m_{\mathbb C}$. Complete by an isometry $U_N$ onto the complex normal. The latter is fixed by $H$. Choose also a **real** orthogonal intertwiner
$$
          R:\mathfrak m\oplus\mathbb R^m\longrightarrow W ,
                        \qquad m=\dim_{\mathbb C}N_q .
$$
It exists because $(S_q,U_N)$ intertwines the complexifications. Some real linear combination of its real and imaginary parts is invertible by evaluating the determinant polynomial at $i$, then taking the real orthogonal polar factor. Put
$$
            U_q=R(S_q,U_N)^\dagger,\qquad
            \Phi_q(h)=\chi_{D_W(h)}(U_q).                           \tag{5}
$$
One may choose $R$ once on a constant-$H$ patch. These formulas also work with zero-size modules.

At links $h$ in $H$ and scalar background $\lambda q$ at every site, $\lambda>0$, the nonzero positive-chirality Yukawa rows are
$$
                  -i b S_q^\dagger,\qquad b=\lambda y_+ B_q .
$$
Indeed $Y^+_a(q)=-i(T_aq)^\dagger$. More generally replace $b$ by any positive real function of $B_q$. The whole integral on the fermions including the unbroken gluinos is
$$
              p_{\mathfrak h}(h)\,p_0^m\,
                  \Phi_q(h)\,\det\!\big(P_{\mathfrak m}
                                      + b^2(I-P_{\mathfrak m})\big)^{1/2}.
                                                                    \tag{6}
$$
To prove it first use the real identification $R$ giving the block (1), unbroken gluinos and free fixed matter. Next apply $U_q$ to the summed matter in this reference interaction. It produces the indicated row by $R^\dagger U_q=(S_q,U_N)^\dagger$. Section 2 gives (5). Both the choice of $R$ and the completion on fixed directions drop out by (4), since the free fixed block is invertible. All light **summed** insertions in the corresponding normal frame can be retained by the same substitution. For the unbroken gauge rows the transformation acts only on matter and therefore changes no gluino insertion.

For real $q$ use real $S_q$ and completion. Then $\Phi_q=1$, even on topologically nontrivial links and even with unbroken gluino insertions. For complex $q$ the phase has unit modulus, is smooth in each supported patch, and satisfies
$$
                       \Phi_{e^{i\theta}q}(h)
                             =e^{-i\theta\nu_{\mathfrak m}(h)}\Phi_q(h).
                                                                    \tag{7}
$$
This follows from $S_{e^{i\theta}q}=e^{i\theta}S_q$ and (4). The singular values are unchanged. At infinite mass, (3) vanishes in a nonzero index block because a chiral imbalance at zero is balanced at $D=1$. At unit mass (7) still applies. Dropping the phase at unit mass on the basis of the nonnegative modulus would violate the anomalous Ward identity.

## 4. When the phase drops out of the vacuum

Suppose $H$ is connected semisimple and use a simultaneous logarithm collar for the restricted links as in [Common index (1)–(2)](common_index.md). For the following argument include the adjoint of every simple ideal, the faithful restriction and the real matter blocks. One can require the corresponding small neighborhood when choosing the initial collar by compactness of the stabilizer and its faithful embedding. If $p_{\mathfrak h}(h)\ne0$, the adjoint index of **every** ideal is zero. Their direct sum is invertible. By Common index all corresponding invariant curvature numbers vanish, since the invariant quadratic form of each ideal in its adjoint is nonzero. Every invariant trace quadratic form on the semisimple algebra is a linear combination of these, also on a central quotient. Thus each real $H$ submodule in $W$ has index zero. For this last statement the same small-norm and logarithm estimates hold on every invariant summand by restriction, or use the finitely many real isotypic types.

Diagonalize the imaginary symmetric part $A$ of the logarithm from section 2 by real orthogonal transformations. Its eigenspaces are real $H$-modules. Each gives zero in $\operatorname{Tr}A\Gamma(1-D_W)$. Hence everywhere on the supported links
$$
              \Phi_q(h)\,p_{\mathfrak h}(h)=p_{\mathfrak h}(h).      \tag{8}
$$
For disconnected or toral stabilizers (8) cannot be inferred just from invertibility of the unbroken gluino. Also (8) must not be divided by a zero: gluino insertions which soak the zero modes can retain the phase. See [the root calculation](cartan_phase.md) for a concrete case, [the normalized vertex](unit_mass.md) for the new small-mass measure and [the replay](check_paired_mass.py) for finite sign and index tests.
