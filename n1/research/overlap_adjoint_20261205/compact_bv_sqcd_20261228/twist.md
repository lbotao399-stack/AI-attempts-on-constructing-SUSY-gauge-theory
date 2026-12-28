# Two-letter operators in the holomorphic twist

This is a benchmark for [the physical comparison](twist_physical.md) and the [owner's proposal](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305#issuecomment-8143826656). We compute at **every holomorphic derivative order** and finite color. For pure simple gauge algebra the tree two-letter sector is a three-term Koszul complex under the triangle. For SQCD the matter moment map removes the first term, the flavor trace reaches the gluino pair, and an improved current survives. There is also a test against possible higher incoming differentials in the cubic fan prescription.

All equalities here concern a perturbative complex of local operators over $\mathbb C$. Short-distance comparison to a nonperturbative source requires separate proof. Neither a new lattice path integral nor a claim of exact equality of the two quantum products is used.

## 1. Inputs and conventions

* [Budzik and Kulp, arXiv:2512.07771v3](https://arxiv.org/pdf/2512.07771v3), (3.1)–(3.20), (3.32)–(3.37), including footnote 23. We use the component pair map in its unit triangle convention. The original pure theory is discussed in [arXiv:2306.01039](https://arxiv.org/abs/2306.01039), especially (3.40)–(3.42), section 5 and appendix C. Coefficients from different conventions cannot be superposed.
* [Li, Liu and Chang, arXiv:2611.24160v2](https://arxiv.org/pdf/2611.24160v2), sections 3–6, in particular Corollary 4.8 and Theorem 5.1 (5.5) for the fan support, and (8.7), footnote 18 for a convention comparison. We state where we assume the perturbative graph prescription. A cubic gauge anomaly must vanish to use its differential.
* The [component engine](twist.py) and [exact checks](check_twist.py) use the active-pair method. They do not import numerical coefficients from the $N=4$ calculation in [the user's fan project](https://github.com/lbotao399-stack/quantum-lifts-results/blob/main/algorithms/pure_jet_orders_20261205/FANS.md). In particular the field content, tree equations and cubic vertices below are for $N=1$ with zero superpotential.

Let $\mathfrak g$ be compact simple, with an invariant positive inner product, real orthonormal basis $t_A$, $[t_A,t_B]=f_{ABC}t_C$ and
$\sum_{A,C}f_{ACD} f_{ACE}=C_A\delta_{DE}$. Here $C_A$ with no summation is the adjoint Casimir. With $-2\operatorname{tr}_{\rm fund}$ for $SU(N)$ it equals $N$, by completeness of the traceless matrices. One must transform the metric and all contractions when changing basis. Take an optional unitary matter space $E$ with anti-Hermitian generators $T_A$. It includes **all** flavors, for example $(\mathbf N\oplus\overline{\mathbf N})^{N_f}$. Below $T_E$ is defined by $-\operatorname{tr}_E T_A T_B=T_E\delta_{AB}$. For this example $T_E=N_f$. Use commuting $b^A,\gamma^i$ and odd $c^A,\beta_i$. With left odd derivations the tree rules are
$$
 \begin{aligned}
 Q_0 c^A&=\tfrac12 f_{ABC}c^B c^C,&
 Q_0 b^A&=f_{ABC}c^B b^C-\beta T_A\gamma,\\
 Q_0\gamma&=c^A T_A\gamma,&
 Q_0\beta&=\beta T_A c^A .
 \end{aligned}                                                            \tag{1}
$$
These signs give $Q_0^2=0$ by the representation identity and equivariance of the moment map. The pure rule omits the matter terms. Work with polynomials in ordinary derivatives $\partial^I$ in the two holomorphic directions. The relative space consists of constant-gauge invariants **omitting undifferentiated $c$**. In (1) the terms with undifferentiated $c$ cancel there. Keep total derivatives. The gauge ghost in (1) is a twisted field. It is distinct from the commuting rigid spinor of [BV](bv.md).

Use lower labels $1,2$ with $\epsilon^{12}=+1$ and $\partial^i=\epsilon^{ij}\partial_j$. In the PDF, (3.9), (3.10), (3.35) and (3.36) contract **lower then upper**. Thus
$$
 \omega(x,y)=x_1y_2-x_2y_1,\qquad
 \partial_i f\,\partial^i g=\partial_1 f\,\partial_2g-\partial_2f\,\partial_1g .
$$
Interchanging the two heights as in the shorthand in the issue reverses the sign with this fixed epsilon. There is also a factor $1/2$ at zero shift.

## 2. Shifted triangle and a check on its square

For the letter at $z$ first, $w$ second, and outputs $f,g$, define
$$
 D_{w,z}(f,g)=
 \int_{s,t\ge0,\ s+t\le1}
  \partial_i f((1-s)z+s w)\,\partial^i g(tz+(1-t)w)\,ds\,dt .                   \tag{2}
$$
The integral is formal Taylor integration. Expanding about $z,w$ gives $(s^nt^m)/(n!m!)$ times the two directional derivatives toward the opposite endpoints. Its integral is $1/(n+m+2)!$, exactly (3.9). This derivation fixes **which input jet acts where**. In particular $D_{w,z}(f,g)=-(-1)^{|f||g|}D_{z,w}(g,f)$. To label an ordered pair by a polynomial $P$, $x^I y^J$ denotes $\partial^I$ on the first and $\partial^J$ on the second. In this symbol notation (2) outputs
$$
 \omega(x,y)\mathcal T P(x,y),\qquad
 \mathcal T P=\int_\triangle P((1-s)x+t y,sx+(1-t)y)\,ds\,dt .                \tag{3}
$$
The sum $k=x+y$ is preserved, so total derivatives commute with this map. Exchange of $x,y$ commutes with $\mathcal T$. In $k,d=x-y$ it sends $d$ to $(1-s-t)d+(t-s)k$ inside the integral. On the top degree $m$ in $d$ the diagonal multiplier is $1/((m+1)(m+2))$. This proves invertibility on each polynomial degree. Crucially it also preserves the ideal $(\omega^a)$ for each $a\ge0$, because the determinant of the substitution is $1-s-t$.

For an explicit Taylor algorithm allocate $I=A+B,\ J=C+D$ to $x,y$ respectively. Before multiplying by $\omega$, the output $x^{A+C}y^{B+D}$ has the two multinomial coefficients $\binom IA\binom JC$ times
$$
 \sum_{h=0}^d (-1)^h\binom dh
 \frac{c!\,(a+b+h+1)!}{(b+h+1)(a+b+c+h+2)!},
 \quad (a,b,c,d)=(|A|,|B|,|C|,|D|).
$$
Indeed integrate $(1-s)^a t^b s^c(1-t)^d$ first in $t$. [The replay](check_twist.py) compares with independent expansion of the original exponentials through total input order six.

Write $D$ for (2), with the argument order inherited from each displayed input. With $W=0$, the nonzero rows of the component triangle are
$$
 \begin{aligned}
 Q_1(b^A c^B)&=f_{ACD} f_{BCE}D(c^D,c^E),\\
 Q_1(b^A b^B)&= f_{ACD} f_{BCE}[D(c^D,b^E)-D(b^D,c^E)]\\
 &\quad+(T_BT_A)^i{}_j D(\gamma^j,\beta_i)
              -(T_AT_B)^i{}_j D(\beta_i,\gamma^j),\\
 Q_1(\beta_i\gamma^j)&=-(T_B T_A)^j{}_i D(c^A,c^B),\\
 Q_1(b^A\gamma^i)&=f_{ABC}(T_B)^i{}_j D(c^C,\gamma^j)
                        -(T_BT_A)^i{}_j D(\gamma^j,c^B),\\
 Q_1(\beta_i b^A)&=-f_{ABC}(T_B)^j{}_i D(\beta_j,c^C)
                        +(T_AT_B)^j{}_i D(c^B,\beta_j).
 \end{aligned}                                                             \tag{4}
$$
For longer words move each active pair to the front, preserving its order, with the Koszul sign. Replace it there and sum over all unordered pairs of positions. In particular products of traces can have cross terms.

**Lemma.** On every pair, with arbitrary derivative labels, $Q_1^2=0$ if
$\operatorname{tr}_E(T_A\{T_B,T_C\})=0$. No color singlet condition is needed here.

Only $bb$ can contribute. For the pure terms, $Q_1$ on $c^D b^E$ at two new points is the same ordered output as on $b^D c^E$. This follows by reversing the input, exchanging the two odd output labels and using the exchange rule of (2). Differentiation in the new points preserves the equality. The minus sign in (4) cancels them. The two matter contributions have the same double kernel on $c^X,c^Y$, with coefficient
$$
  \operatorname{tr}(T_A T_B T_Y T_X)-\operatorname{tr}(T_B T_A T_X T_Y).
$$
Twice this is the sum of the traces of $[T_A,T_B]\{T_Y,T_X\}$ and $\{T_A,T_B\}[T_Y,T_X]$. It vanishes by the stated hypothesis. In particular a dual pair works by transposition. This proof also shows why using only one orientation in (4) is unsafe.

**Longer words.** For $SU(2)$ put $B=\sum_A b^A b^A$ and use $f_{123}=+1$. In the unit convention an explicit identity of polynomials is
$$
 Q_1^2(B^2)=-\tfrac53 Q_0
 \left(f_{ABC}\,b^A\partial_i\partial_j b^B\,\partial^i\partial^j c^C\right)
 \ne 0 .                                                                    \tag{5}
$$
The proof by expansion in [`test_su2_four_letters](check_twist.py) enumerates the six active pairs, applies (3)–(4) twice, collects exterior coefficients and compares all 72 nonzero monomials with the tree calculation. This gives a possible value of $Q_2(B^2)$ modulo $Q_0$ cycles for the order-two consistency equation. It does not compute a particular two-loop scheme's cycle part. In particular an ordinary Leibniz extension of the two-letter answer fails.


## 3. The complete pure relative two-letter sector

For the rest of the note use
$$
 R=\mathbb C[k_1,k_2],\quad
 B=b^A b^A,\quad J_i=b^A\partial_i c^A,\quad S=\partial_1c^A\,\partial_2 c^A .
$$
Here $k_i$ means total differentiation. These are **component sums**. In a fundamental matrix notation with anti-Hermitian generators each sum is $-2$ times the corresponding trace.

**Theorem.** At length two the relative tree cohomology is free over $R$ on $B,J_1,J_2,S$. In the unit convention the triangle is
$$
  B\ \longmapsto\ C_A(k_2J_1-k_1J_2),\qquad
  J_i\ \longmapsto\ (C_A/2) k_i S,\qquad S\ \longmapsto\ 0 .                  \tag{6}
$$
Its cohomology on this sector is $\mathbb C S$. This includes $SU(2)$ and all other compact simple algebras. For an abelian factor both nonzero arrows disappear and the invariant-theory argument below changes.

**Tree proof.** There is one invariant two-index tensor on the adjoint of a simple Lie algebra. Use a symmetric polynomial $P(x,y)$ for $bb$, arbitrary $P$ vanishing at $y=0$ for $bc$, and alternating $P$ vanishing on either axis for $cc$. These symbols use the symmetrized or antisymmetrized representative so no word is counted twice. Evaluate the coefficient of three independent momentum labels in $Q_0$ by (1). A product at one point adds its two labels. After extracting the nonzero $f$ the conditions are
$$
\begin{array}{ll}
 bb:& P(x+r,y)=P(x,y+r),\\
 bc:& P(x,r+y)=P(x+r,y)+P(x+y,r),\\
 cc:& P(r+x,y)+P(x+y,r)+P(y+r,x)=0 .
\end{array}                                                                 \tag{7}
$$
For example the two placements of the new $c$ in $[c,b]\partial^J c$ have the same sign from the two antisymmetries. They oppose the placement from $b\,\partial^J [c,c]/2$. For $cc$ the odd sign of the second variation is offset by the antisymmetry of $P$, leaving the cyclic sum. Polarization in the field components proves necessity as well as sufficiency, even at rank one.

For fixed total $k$, write $p_k(u)=P(k-u,u)$. The first condition says $p_k$ is constant. The second says it is additive, hence linear in $u$. The third also gives additivity by $p_k(k-u)=-p_k(u)$ and requires the linear form to kill $k$. Such a form is a polynomial multiple of $k_1u_2-k_2u_1$ by coprimality. These are exactly the four towers stated. There is no length-one invariant and $Q_0$ increases length by one. Thus there are no boundaries into them. Independence follows from the same polynomial symbols.

**Triangle proof.** Contraction of the two $f$'s in (4) gives $C_A$. At equal shifts the two $bb$ terms contribute equally. The coefficient is
$C_A\sum_A(\partial_1 c^A\partial_2 b^A-\partial_2 c^A\partial_1 b^A)$,
the first arrow of (6). For $J_i$ differentiate the **second input**. The outgoing $cc$ symbol is $C_A\omega(x,y)(x_i/6+y_i/3)$. Project to alternating symbols. It becomes $C_A\omega k_i/4$, while $S$ has symbol $\omega/2$. This gives the second arrow. The last follows from $Q_1(cc)=0$. Equation (3) extends the result to all derivatives. The sequence is the Koszul complex of $k_1,k_2$ with nonzero scalars. The only kernel on the middle pair consists of multiples of $(k_2,-k_1)$, all in the image. The last cokernel is $R/(k_1,k_2)$.

It matters that the tree equation was imposed. On unrestricted relative $bc$ symbols (3) takes the **symmetric** part of $P$ and multiplies the transformed answer by $C_A\omega$. Many additional kernel vectors there fail (7).

## 4. Quarks, the Konishi row and the improved current

Suppose $E\ne0$ has no trivial or adjoint summand and is free of the cubic gauge anomaly. This includes fundamental SQCD at every $N_c\ge2$ and $N_f\ge1$. Write $\mathcal C=\mathrm{End}_{\mathfrak g}(E)$ and
$$
 K_M=\beta M\gamma,\qquad
 -\operatorname{tr}_E(M T_A T_B)=t(M)\delta_{AB},\qquad M\in\mathcal C.
$$
The tensor is invariant, and its antisymmetric part vanishes by perfectness and commutation with $M$. In particular $t(1)=T_E>0$. Define
$$
 J'_i=J_i-\beta\partial_i\gamma,\qquad
 r=1-C_A/T_E,\qquad
 \mathcal J_i=J'_i+\tfrac r2 k_i K_1 .                                       \tag{8}
$$

**Theorem.** The relative tree cohomology at length two is the free $R$-module on
* $S$, both $J'_i$, and the $K_M$ for a basis of $\mathcal C$,
* $\gamma^i\gamma^j$ contracted against a basis of $(\mathrm{Sym}^2 E^\vee)^{\mathfrak g}$,
* $\beta_i\beta_j$ contracted against a basis of $(\bigwedge^2 E)^{\mathfrak g}$.

The triangle gives
$$
 Q_1 K_M=t(M)S,\quad Q_1 J'_i=\tfrac12(C_A-T_E)k_i S,\quad
 Q_1\mathcal J_i=0 .                                                          \tag{9}
$$
It kills $S$ and the two equal-species matter families. After taking this cohomology keep the two $\mathcal J_i$, the $K_M$ for $\ker t$, and the two equal-species families with all total derivatives. Neither $B$ nor $S$ remains. The $r$ of (8) is exactly $1-N_c/N_f$ for the fundamental pairs. This is a result in the twist independent of the common-sector assumption needed to turn [the finite R identity](regulator.md#a-finite-axial-identity-including-the-Yukawa-interaction) into the smooth index formula.

**Proof.** The exclusions on $E$ rule out invariant cross terms of one adjoint and one matter field. In the variation of a $bb$ polynomial the $b\beta\gamma$ coefficient is proportional to $T_A P(x,y+r)$. Nothing else has this content, so $P=0$. The $bcc$ and $ccc$ conditions remain (7). Variation of $\gamma\gamma$ or $\beta\beta$ gives the first condition of (7) on the corresponding tensor, since the action on its two slots is opposite by invariance. More explicitly a tensor killed by all $T_A$ on one slot would have that slot in a fixed subspace, which is absent. This proves that only total derivatives occur. Equal-point statistics select the symmetric and alternating contractions in the statement.

For the mixed term write its symbol as a $\mathcal C$-valued $P(x,y)$, in order $\beta,\gamma$. Its $c^A$ coefficient with momentum $u$ comes from the difference
$P(x+u,y)-P(x,y+u)$ times $T_A$, with $\beta$ to the left. The map $M\mapsto(MT_A)_A$ is injective since $\mathfrak g E=E$. On the other hand
$$
 Q_0 J_i=-(\beta T_A\gamma)\partial_i c^A=Q_0(\beta\partial_i\gamma).
$$
The $bcc$ condition first selects $\sum_i F_i(k)J_i$. Subtract $\sum_i F_i(k) J'_i$. The remaining $\beta\gamma$ symbol must satisfy the first difference equation with zero right side and hence equals $M(k)$. This proves spanning and independence. Again there is no incoming tree boundary.

In (4) the color trace on $K_M$ contributes $t(M)$ and the zero-shift triangle on the two odd outputs contributes $S$. Differentiating the second input gives $T_E k_i S/2$ exactly as in (6). This proves (9). In particular with one copy of the defining representation and its dual the two contributions to $t(1)$ add, while their difference for baryon number cancels. For $N_c=2$ the enhanced commutant is included automatically. The bare $B$ triangle now also contains the matter row
$$
 \sum_A(T_A^2)^i{}_j
  \big[D(\gamma^j,\beta_i)-D(\beta_i,\gamma^j)\big] .
$$
The tree obstruction already prevents treating this row as a map out of a pure $B$ class in SQCD.

For one $SU(2)$ pair, $E$ is two copies of the doublet. The dimensions for $K_M,\gamma\gamma,\beta\beta$ are $4,1,3$. Thus the tree dimensions at homogeneous derivative order $n$ are $8(n+1)+2n+\max(n-1,0)$, versus $(n+1)+2n+\max(n-1,0)$ for pure. The [rank calculation](check_twist.py) builds the actual component matrices using the commuting right quaternion multiplications, including invariant tensors with nontrivial derivative exchange, and verifies both formulas for $0\le n\le4$. It also uses explicit $SU(3)$ matrices to check the paired trace and baryon signs, and the degree-four trace identity after the triangle.


## 5. A higher-order boundary test using parallel momenta

We can say more under explicit graph hypotheses. Work in the relative **polynomial** complex with formal series in $\hbar$ and differential $Q=\sum_{n\ge0}\hbar^n Q_n$. Assume (1), the pair map (4) up to common nonzero normalizations, and the cubic fan prescription of Li–Liu–Chang cited above. The only properties of $Q_{n\ge1}$ needed are these:

1. It hits $n+1$ distinct letters and returns two, leaving the other letters in the word.
2. In every such term the two new output momentum symbols $x,y$ supply a factor $\omega(x,y)^n$.

These are the spoke count and prefactor in (5.5) there. The Taylor shifts differentiate the remaining exponential and do not divide by the prefactor. Cubic interactions here have no holomorphic derivatives on their slots. In particular a positive-loop term on any word vanishes when **all its output momenta are parallel**, including the spectator momenta. In a two-letter output with $n\ge2$ it vanishes modulo $\omega^2$ even after arbitrary derivatives. This discussion assumes a common convention related by constant changes of letters and loop unit. A source scheme with extra local redefinitions has to transport these statements.

**Proposition.** The survivors listed after (6) and (9) have literal closed representatives to all orders in this prescription. No nonzero finite combination of those representatives becomes a boundary even after adjoining $\hbar^{-1}$.

**Proof.** There are too few letters for a fan with $n\ge2$, and both lower rows vanish on each representative. For the incoming assertion suppose $QY$ has a specified nonzero combination as its coefficient of order zero and all negative coefficients vanish. Allow $Y$ finitely many negative powers. Write $Y_{j,l}$ for its order-$j$, length-$l$ term. There is no relative invariant at length one. Accordingly the length-two order-zero output is
$$
                   Q_1 Y_{-1,2}+\sum_{n\ge2} Q_n Y_{-n,n+1}.                   \tag{10}
$$
In pure theory $S$ has derivative degree two. A relative $bc$ input already has a derivative and (3) adds two. The other possible inputs and higher fans cannot reach this $cc$ symbol at degree two. This proves the pure claim.

In the matter case (10) vanishes on parallel momenta. Each equal-species or $K_M$ survivor has a tensor depending only on $k=x+y$, unchanged by restriction to parallel momenta. Thus these terms must vanish if no current is involved. To separate the currents first read their $bc$ symbol. For $\sum F_i(k)\mathcal J_i$ it is $\sum F_i(k)y_i$. On parallel momenta this forces $k_1F_1+k_2F_2=0$, hence $(F_1,F_2)=H(k)(k_2,-k_1)$. The remaining symbol is $-H(k)\omega(x,y)$, up to the chosen word order. An extra argument is needed because it vanishes on the test locus.

Apply the same restriction to the **length-three order-minus-one** equation. Every positive-loop term vanishes there, leaving $Q_0Y_{-1,2}$ zero on parallel triples. Its $b\beta\gamma$ part can come only from the $bb$ polynomial $P$ of $Y_{-1,2}$ and is a nonzero constant times $T_A P(x,y+r)$. Thus $P$ vanishes whenever its arguments are parallel. The ideal of this locus is $(\omega)$, since the $2\times2$ determinant is irreducible and its complex zero set is exactly the parallel pairs. Equivalently divide in $y_2$ after inverting $x_1$, and then use coprimality with $x_1$. By (3) the $bc$ output of $Q_1 Y_{-1,2}$, which can only originate from $bb$, is now in $(\omega^2)$. Every other term of (10) is already in that ideal. But $H(x+y)\omega\in(\omega^2)$ implies $H=0$ by taking $y=0$ after cancellation. Hence there is no current component either, and the earlier test rules out all the rest. $\square$

This proves survival of this subspace in the stated **perturbative** complex. It does not classify longer leading words, use large-rank trace independence, or say whether the classes are independent of nonperturbative effects. The two-letter product appearing in a physical local scheme might differ from the letter polynomial by contact terms. Even in the perturbative prescription (5) is a reason to keep the marked quantum product separate.


## 6. Marked binary products on these contracted jets

There is an extension of the [existing pure $B$ count](../../overlap_np_signed_bridge_20261228/np-QO-pure-BF-all-loop-letter-count-dec28.md). In the polynomial marked-edge prescription of Li–Liu–Chang (6.28)–(6.30), **every invariant contraction of two single jets in sections 3–4** has the same value with $\star$ as with the displayed ordered point product. This includes separate derivatives on both inputs.

Indeed an order-$n$ graph has $n$ cubic interaction vertices and $2n$ physical contractions. The single auxiliary mark consumes no physical field. So $2+3n-4n=2-n$ fields remain. A one-field result has an invariant single color coefficient, impossible here since neither adjoint nor matter has a trivial summand. For $n=2$ all vertices are fully contracted, so all external currents $\lambda_v$ are zero. All $y_e$ and their Schwinger differentials vanish by linearity in the sources. Each contracted input derivative in (6.29) only multiplies by an edge current, and the positive-order current volume already vanishes. There is no scalar correction. Larger $n$ is impossible. This also holds when the contracted sum, as opposed to an individual colored letter, is the relative invariant. It would not justify omitting cross terms on products of **composite** operators or adding independent local counterterms in a different scheme.
