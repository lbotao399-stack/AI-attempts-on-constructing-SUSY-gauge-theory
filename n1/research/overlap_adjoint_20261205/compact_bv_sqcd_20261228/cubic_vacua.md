# Finite models without a soft scalar mass

The regulator allows a gauge-invariant **superpotential**. This is a different choice from a mass only on the squarks. First we give results on the prescribed finite denominator at fixed $g$, including the actual massive quark Hessian. Then we construct genuinely massless cubic examples and give a baryonic obstruction to that construction. These are statements about the finite action with the continuum classical table of [matter BV](matter_bv.md). Its explicit finite Ward breaking still applies.

## 1. A superpotential mass for every paired representation

Use the finite [regulator](regulator.md) with $t=0$, $y_\pm=g/\sqrt2$, $g>0$ prescribed, $n=\dim W>0$, and
$$
                   \mathcal W(\phi)=M\phi^T\phi/2,\qquad M>0 .
$$
For the realification of a unitary representation this is $M\sum_f\widetilde Q_f Q_f$. Write $Z_M$ for the original single denominator and $Z_{M,\rm abs}$ for the same integral with absolute value of the full Pfaffian. Use $m=n-k$ of [the Higgs theorem](higgs_limit.md), $k$ the maximum real orbit rank. Then
$$
 \begin{aligned}
 \lim_{M\downarrow0} M^{2m} Z_M
   &=\lim_{M\downarrow0} M^{2m} Z_{M,\rm abs}
                                  = C>0,\\
 \lim_{M\to\infty} Z_M
   &=\lim_{M\to\infty} Z_{M,\rm abs}
     = 2^{-2nV}\!\int dU\, W(U)\,p_{\rm ad}(U)\,\tilde p_W(U)>0 .             \tag{1}
 \end{aligned}
$$
The constant $C$ is exactly (2) of the Higgs theorem in the original plaquette units. In particular **only finitely many positive masses** can have zero denominator at a fixed cutoff and $g$. There is no exceptional sequence accumulating at either endpoint. All sufficiently small positive masses work with the supersymmetric mass term itself. For any countable list of cutoffs, bare couplings and prescribed positive masses, one common multiplier of the masses arbitrarily close to one works simultaneously.

**Small mass.** The scalar potential adds exactly $M^2\|\phi\|^2$. Set the $t$ of the Higgs estimates equal to $M^2$. In the $(\eta,L_\eta)$ variables the sole further change is the bounded block $(M/2) C$ on the summed matter column. In the singular-value congruence of [Higgs section 3](higgs_limit.md) it never increases by rescaling, since only broken gluino rows are divided down. Thus the domination estimate holds with the same powers uniformly for $0<M\le1$. The new block tends to zero in the finite limiting matrices on every principal chart. This proves the first line of (1) by the same dominated limit, including the absolute case, augmented source rows, the residual unbroken-link law and the Gamma law of $M^2\sum_x\|\phi_x\|^2$. In particular the exact [meson laws](mesons.md) apply with the mesons and baryons scaled as there using $M^2$.

**Large mass.** Put $\phi=z/M$, in the actual finite integral. This costs $M^{-2nV}$ in volume. The scalar Gaussian becomes $e^{-\|z\|^2}$ in the full counting norm, with the additional nonpositive exponent tending to zero. In the matter sector in $(\eta,L)$ variables the block before charge multiplication is
$$
                       \begin{pmatrix}D_W-1&1\\1&M/2-1\end{pmatrix}.
$$
Rescale the $4nV$ coordinates of $L_\psi$ by $M^{-1/2}$ by congruence. This puts exactly the volume factor into the Pfaffian. The off-diagonal blocks vanish and $L_\psi$ now has diagonal coefficient $1/2$ in the limit. Its cross terms with the gluino are $O(M^{-3/2}\|z\|)$. The remaining matter matrix is $C(D_W-1)$, giving the **complementary** Pfaffian $\tilde p_W=\operatorname{Pf}(C(1-D_W))$ with the given orientation. The sign change costs $(-1)^{2nV}=1$ and the free charge packet at even $V$ has Pfaffian one. The gluino contributes $p_{\rm ad}=\operatorname{Pf}(CD_{\rm ad})$. Dominated convergence by a polynomial times the scalar Gaussian proves the second line also with a continuous link spectator. The complementary Pfaffian is nonnegative by the same real Majorana argument as in [regulator section 2](regulator.md#2-the-one-gluino-result), or continuity in $C[\mu+(1-\mu)D_W]$ as $\mu\to\infty$ after division by $\mu^{2nV}$. Both are strictly positive near identity links. Thus the heavy limit at this cutoff retains a nonconstant weight in general. Replacing the heavy pair by a constant beforehand would miss it.

The integral is real analytic on $M>0$, by continuing the mass in both chiral Hessians and the scalar square to a complex neighborhood where $\operatorname{Re}M^2>0$ and using polynomial Gaussian domination. The limits in (1) and compactness away from them prove finiteness of the zero set. The countable statement follows by avoiding the union of the corresponding finite sets of ratios. The same proof gives (1) along $t\ge0$, $t+M^2\to0$ with $(t+M^2)^m$ in place of $M^{2m}$ in the first line.

**Reality check.** When the superpotential coefficients are real in the real color basis, the empty integral is real for the periodic scalar prescription, also for nonzero real $t$. In fact $J=\operatorname{diag}(i\sigma_2,i\sigma_2)$ satisfies $D J=J\bar D$, $J^T C J=C$ and preserves the two projectors. Replace $\phi$ by $\bar\phi$. In the conjugate skew matrix the Yukawa entries then need one minus sign since $\bar H_a=-H_a$. Apply $J$ to every spin packet, with an additional minus on both gluino packets. This gives the required congruence, with determinant one. The Hessian conjugates directly and the squared moment is unchanged. The scalar change preserves the measure. This proves reality without any assertion of a positive Pfaffian configuration by configuration. In particular $Z_M$ is strictly positive near both ends. For a complex polynomial the leading empty value in [the coupled limit](coupled_box.md) still has positive real part.


## 2. Lifting all D-flat directions by homogeneous cubics

Let $E=W_{\mathbb C}$ and suppose
$$
 \left.
 \begin{array}{l}
       \mu(z)=0,\\
       f(z)=0\quad\text{for every invariant homogeneous quadratic or cubic }f
 \end{array}\right\}
                  \quad\Longrightarrow\quad z=0 .                            \tag{2}
$$
Adjoin one ordinary neutral chiral field per element of a basis $q_1,\ldots,q_b$ of the invariant quadratics. Denote them by $S=(S_1,\ldots,S_b)$. The enlarged representation is still the complexification of a real orthogonal representation. There exist invariant homogeneous cubics $w(z,S)$ such that
$$
        \mu(z)=0,\quad dw(z,S)=0\quad\Longrightarrow\quad (z,S)=0 .            \tag{3}
$$
One can take a generic choice in the finite-dimensional family
$$
      w=\sum_i S_i q_i(z)+\sum_i a_i S_i^3
                                      +\sum_j b_j f_j(z),                    \tag{4}
$$
where the $f_j$ span the invariant cubics on $E$. More precisely, almost all complex values of the coefficients work, and the successful set is open. Coefficients in $\mathbb Q(i)$ are sufficient with a fixed basis. This construction adds dynamical neutral fields and changes the theory.

**Proof.** On complex projective space in $(z,S)$, away from $S=0,\ f_j(z)=0$ for all $j$, one of the variable cubic coefficients has a nonzero multiplier. The universal equation $w=0$ is therefore smooth in each such chart including the coefficients. At a regular value of its projection to the coefficient space, every zero there has nonzero derivative in a projective direction. Indeed the tangent equation is $d_{\rm fields}w\,\delta x+d_{\rm coefficients}w\,\delta a=0$, with the latter derivative surjective. Apply Sard's theorem in the finite set of projective charts. At a critical point of a homogeneous cubic the value is zero by Euler's identity, so a nonzero critical point for those generic coefficients must have $S=0,\ f_j(z)=0$ for all $j$. At such a point the $S$ derivatives are $q_i(z)$. By (2) there is no nonzero such point with zero moment. The argument includes an empty parameter list when the region outside the common zero set is empty. On the unit sphere the continuous nonnegative quartic
$$
                  \|\mu(z)\|^2/2+\|dw(z,S)\|^2
$$
now has a strictly positive minimum. Compactness gives openness and rational approximation. The minimum proves the growth bound in [coupled box (1)](coupled_box.md) without either a soft scalar mass or a quadratic superpotential.

For any fixed $w$ satisfying (3), take $t=0,\ \mathcal W=g w$. The full theory exists with all its polynomial insertions and a nonzero denominator at every sufficiently small $g>0$ by [coupled box (3)](coupled_box.md). At fixed $N$ the exceptional positive couplings form at most a discrete set. In fact continue $g$ holomorphically in a neighborhood with $\operatorname{Re} g^2>0$ and $\operatorname{Re} g^{-2}>0$, holding the conjugate polynomial coefficients fixed and using the same $g$ on the two chiralities. The strictly confining quartic gives uniform polynomial domination on compact subneighborhoods. Nonzero leading mass and analyticity suffice. It is the *shape* of the zero set of the D- and F-terms that matters here, not positivity of every configuration weight.

## 3. Examples and a limitation from baryons

Here $N_c$ is the number of colors and $f$ the number of defining quark pairs. The arguments are elementary checks of (2).

* $U(N_c)$ with any $f$, and $SU(N_c)$ with $f<N_c$. D-flatness gives $QQ^\dagger=\widetilde Q^\dagger\widetilde Q$. Indeed in the special unitary case their difference is scalar and neither side can be full rank. If the common matrix is nonzero, $\|\widetilde Q Q\|_{\rm HS}^2$ is its squared Hilbert–Schmidt norm. This is a nonzero quadratic reading.
* $SU(2)$ and $SU(3)$ with any $f$. The same argument applies for zero scalar difference. Otherwise either $Q$ or $\widetilde Q$ has full rank, detected by one baryon of degree two or three.
* $SO(k)$ and $O(k)$ with real defining chirals, collected as columns of $Z$. D-flatness says the Hermitian $A=ZZ^\dagger$ is real, by pairing with all real skew matrices. Then the quadratic Gram matrix has $\|Z^T Z\|_{\rm HS}^2=\operatorname{tr}(A^2)$. For $k=1$ the same conclusion holds without an infinitesimal constraint.
* Compact $USp(2k)$ with pairs of defining chirals, using the unitary symplectic matrix $J$ to identify duals. Put all columns in $Z$. In the Hermitian matrices the real orthogonal involution $A\mapsto J\bar A J^{-1}$ has the Hermitian generators as its minus eigenspace, by the symplectic condition. Hence D-flatness gives $A=J\bar A J^{-1}$ and $\|Z^T J Z\|_{\rm HS}^2=\operatorname{tr}(A^2)$. We use the standard real $J$ with $J^2=-I$.

For $SU(N_c)$ with $N_c\ge4$ and $f\ge N_c$, **no homogeneous cubic with only additional neutral fields can give (3)**. Set all singlets and $\widetilde Q$ to zero, and $Q=(I_{N_c},0)$. This is nonzero and D-flat. A possibly nonvanishing derivative of a cubic there would come from three $Q$'s, two $Q$'s and one singlet, or two $Q$'s and one $\widetilde Q$. Their center charges are respectively $3,2,1$ modulo $N_c$, all nonzero. This proves the obstruction for the stated matter and degree. It does not exclude the superpotential mass in section 1, extra charged fields or the [nonresonant boundary prescription](boundary.md).

## 4. Explicit models

For $SU(N_c)$ with $f=1<N_c$ the single cubic
$$
                    w=S\widetilde Q Q+S^3/3
$$
works. If $S\ne0$ the two quark derivatives force $Q=\widetilde Q=0$, contradicting the $S$ derivative. At $S=0$ use the meson argument above.

For **$SU(3)$ with two quark pairs**, or any $N_c>2$ and $f=2$, use four singlets forming a two-by-two matrix $S$, $M=\widetilde Q Q$, and set
$$
    w=\operatorname{tr}(SM)+\tfrac13
                (S_{11}^3+S_{12}^3+S_{21}^3+2S_{22}^3).                      \tag{5}
$$
The quark derivatives imply $QS=S\widetilde Q=0$, hence $MS=SM=0$. The singlet derivative gives $M^T=-C\circ S^{\circ2}$, entrywise, with $C$ the matrix of coefficients $1,1,1,2$ in row order. An invertible $S$ is therefore impossible. If $S=a b^T$ has rank one, restrict to the nonzero supports $I,J$ of $a,b$. The two products require
$$
              C_{I,J} b_J^{\circ3}=0,\qquad
                            (a_I^{\circ3})^T C_{I,J}=0 .
$$
Every nonempty submatrix has maximal possible rank since the entries and determinant are nonzero. It cannot have both a left and a right kernel. Thus $S=0$, $M=0$ and the moment equation forces both quark matrices zero. The coefficient $2$ matters. If replaced by $1$, take $a=b=(1,-1)^T$, $Q=(e_1,e_1)$ and $\widetilde Q=-Q^\dagger$. Then $M$ is the negative all-ones matrix, $QS=S\widetilde Q=0$ and all the F- and D-terms vanish. For $U(N_c)$ the same explicit cubes work for $f=1,2$ also when $f\ge N_c$, since the moment equation is exact equality.

For **one adjoint of $SU(N_c)$** write the scalar as a traceless complex matrix $Z$ and add one singlet. For any real $\lambda>0$ take
$$
         w=\operatorname{tr}(Z^3)/3+
                      S\operatorname{tr}(Z^2)/2+\lambda S^3/3 .               \tag{6}
$$
The moment equation gives normality. The adjoint derivative is the traceless part of $Z^2+SZ$, and the singlet derivative gives $\operatorname{tr}(Z^2)=-2\lambda S^2$. If $S=0$ then $Z^2=0$ and normality gives $Z=0$. Otherwise $Y=Z/S$ satisfies
$$
                   Y^2+Y+(2\lambda/N_c)I=0 .
$$
Both roots have strictly negative real part, contrary to $\operatorname{tr}Y=0$. This includes $SU(2)$, where the cubic trace alone vanishes. The model descends to any central quotient acting on the adjoint. No enhanced supersymmetry is implied.

All of these massless cubic models use real scalar and Majorana integration variables in precisely the sense of [regulator section 3](regulator.md#3-vectorlike-sqcd-with-exact-chiral-columns), i.e. a complex scalar on the complexified real representation, with its complex conjugate and independent Euclidean odd coordinates. The cubic couplings must also appear in the derivatives and equation rows of [matter BV](matter_bv.md). Neither extra singlets nor a nonzero superpotential may be silently dropped when interpreting an observable.
