# SQCD counterterms and what D-flat matching can fix

Consider $SU(N)$ with $N\ge2$, $f\ge1$ fundamental pairs, zero superpotential and the physical generators in the defining metric of [Matching](sqcd_matching.md). We classify neutral polynomial densities of dimension at most four. We then evaluate the actual one-loop counterterm in this basis. One can test extra coefficients by using nonzero moment map backgrounds. There is a precise ambiguity if only parallel D-flat fields are used.

## 1. Symmetries and conventions

We use complexified polynomials including conjugate variables, effective fields after auxiliary elimination, no field equations and equality modulo total derivatives of gauge-invariant polynomials. Require gauge invariance, proper spin symmetry, $SU(f)_L\times SU(f)_R$, baryon $U(1)$ and the anomaly-free continuous $R$ symmetry with
$$
 R(\lambda_+)=1,\qquad
 R(q)=R(\tilde q)=u=1-N/f,\qquad R(\psi_{q,+})=R(\psi_{\tilde q,+})=u-1.
$$
Baryon is $+1,-1$ on the two matter blocks respectively. Conjugates have opposite charges. The use of $R$ as an exact selection on the lattice is subject to the simultaneous index condition in [Winding](winding.md). Use normal chiral variables in testing this symmetry. The result applies to the local polynomial sector, without the unrestricted number of irrelevant terms of a lattice action. It does not classify all counterterms involving external sources, ghosts, antifields, or an uneliminated white auxiliary field.

Write $q$ as an $N\times f$ matrix and $\tilde q$ as an $f\times N$ matrix. Set
$$
 A=q q^\dagger,\quad B=\tilde q^\dagger\tilde q,\quad
 S=(A+B)/2,\quad D=(A-B)/2,\quad
 H_{\rm tl}=H-\operatorname{tr}(H)1_N/N.
$$
Here $D$ is a color matrix made of scalars. The moment map is $\mu_a=2\operatorname{tr}(D T_a)$ for Hermitian generators with $\operatorname{tr}(T_aT_b)=\delta_{ab}/2$. Thus $\|\mu\|^2=2\operatorname{tr}(D_{\rm tl}^2)$ and the D-flat condition is $D=b1_N$.

## 2. Count and representatives

Besides the constant the dimension-two rows are $\operatorname{tr}A,\operatorname{tr}B$. There is no dimension-three scalar. At dimension four the following are independent complex rows.

| Type | Number | Representatives |
|---|---:|---|
| Gauge | 2 | $\operatorname{tr}F_{\mu\nu}F_{\mu\nu}$ and $\operatorname{tr}F_{\mu\nu}\widetilde F_{\mu\nu}$ |
| Spinor kinetic terms | 3 | one for $\lambda$, one for each matter block |
| Scalar kinetic terms | 2 | $\|D_\mu q\|^2,\|D_\mu\tilde q\|^2$ |
| Yukawa | 4 | $\phi^\dagger T_a^{(\phi)}\psi_{\phi,+}^T C\lambda_+^a$ for $\phi=q,\tilde q$, and the two conjugates |
| Quartic in the scalars | $4,6$ or $8$ | the list below |

Here $D_\mu$ is the covariant derivative and $T^{(\tilde q)}$ acts in the dual. We retain the topological density, since a Chern–Simons primitive is not gauge invariant. For $f\ge2$ take
$$
 \begin{aligned}
  &(\operatorname{tr}A)^2,\quad\operatorname{tr}(A^2),\quad
    (\operatorname{tr}B)^2,\quad\operatorname{tr}(B^2),\\
  &\operatorname{tr}A\,\operatorname{tr}B,\qquad \operatorname{tr}(AB).
 \end{aligned}                                                       \tag{1}
$$
For $f=1$ omit $\operatorname{tr}(A^2),\operatorname{tr}(B^2)$ by rank one. For $N=f=2$ add $\det(\tilde q q)$ and its conjugate. This gives **15** dimension-four rows for $f=1$, **19** for $N=f=2$, and **17** otherwise. These are complex vector space dimensions. Hermiticity pairs conjugate coefficients. Reflections, CP, exchange of blocks, supersymmetry and field normalizations can impose additional relations. The numbers are not the number of bare parameters that must be tuned.

**Proof.** At these weights the pure-spin and curvature part uses the unique invariant color pairing. The chiral gluino mass violates $R$. A matter mass of two Weyl fermions would have $R=-2N/f$ or its opposite. A mixed two-spinor term with one gluino needs a scalar for color and baryon. A scalar of opposite chirality to the matter scalar then gives the displayed Yukawa contraction, with adjoint multiplicity one in the endomorphisms. A scalar from the opposite matter block instead has total $R=2u$ or its opposite. This only vanishes if $f=N$, when the two distinct flavor groups prevent a singlet. A term with three matter variables has odd baryon parity. A term with one curvature and two scalars has an uncontracted two-form. After integration by parts, the two-derivative scalar term and one-derivative fermion term give the kinetic rows. No flavor-singlet holomorphic scalar pair of zero $R$ and baryon is possible. This excludes mixed scalar kinetic terms as well. In using proper lattice symmetry one gets the same scalar list at this order. The signed coordinate flips in pairs and the even permutations give the usual invariant vector pairing and no invariant two-form. On two two-forms the possibilities are equal or complementary index pairs, giving the metric and the oriented volume form. Four equal coordinate indices vanish by curvature antisymmetry. In the spinor bilinears the scalar, vector and two-form channels follow from the Clifford basis. A vector can pair with the derivative only in the vector channel. This also excludes terms using a single unpaired derivative on scalar fields.

For quartics let $a,b,c,d$ count respectively $q,\tilde q,q^\dagger,\tilde q^\dagger$. Baryon requires $a-c=b-d$. If $u\ne0$, $R$ requires $(a-c)+(b-d)=0$. Thus both differences vanish. For $u=0$, their common value must be a multiple of $f=N$ by the centers of the flavor groups. At total four the additional cases are $(2,2,0,0)$ and its reverse at $N=f=2$. The two flavor determinants give exactly the extra pair stated above. In the balanced cases the unitary invariant contractions are the two pairings in each channel. Possible paired epsilon tensors reduce to antisymmetrized pairings. They give precisely (1). To check independence take one matrix zero and vary the nonzero singular values of the other. For the cross terms vary the angle between two rank-one images. The additional pair is distinguished by its two opposite formal phase weights under a common scalar phase. This proves the counts including low ranks.

**Enhanced two-color symmetry.** With $N=2$ the defining representation is pseudoreal. If the full $SU(2f)$ action is imposed, turn the dual block into a fundamental with the unit antisymmetric tensor and write the result as a single $2\times2f$ matrix $P$. The baryon generator is already in this flavor group. There is one mass term $\operatorname{tr}K$ with
$$
        K=P P^\dagger=A+\operatorname{tr}B\,1_2-B .
$$
There are two quartics $(\operatorname{tr}K)^2,\operatorname{tr}K^2$. At $f=2$ the putative invariant using four holomorphic columns would be the Pfaffian of the antisymmetric matrix $P^T\varepsilon P$ of rank at most two. It vanishes identically. At $f=1$ the holomorphic determinant has nonzero $R$. The other possibilities follow by the same charge tests. The spinor kinetic count is two, the scalar kinetic count one, and the Yukawa count two including conjugation. With the two gauge rows this gives **nine** dimension-four densities. This distinction matters when starting from a theory with two colors.

The results can be reproduced using [the exact spin and flavor decomposition](operator_counts.md#1-usage). For example the $SU(3)$ case with $f=3$ returns multiplicities $1,2,17$ at weights $0,2,4$ after both neutral and spin-scalar projections.

## 3. The measured combination in this basis

The positive matrix of [Matching (2)–(3)](sqcd_matching.md#1-what-to-put-in-the-integrand) is denoted here by $Q_{\rm adj}$ to distinguish it from a squark. For the two blocks
$$
 \begin{split}
 (Q_{\rm adj})_{ab}&=2\operatorname{tr}(A T_a T_b+B T_b T_a),\\
 \operatorname{tr} Q_{\rm adj}&=\frac{N^2-1}{N}\operatorname{tr}(A+B),\\
 \operatorname{tr} Q_{\rm adj}^2
    &=\frac{2(N^2-4)}{N}\operatorname{tr}(S^2)
      +2(1+2/N^2)(\operatorname{tr}S)^2
      +2N\operatorname{tr}(D_{\rm tl}^2).                           \tag{2}
 \end{split}
$$
Thus the full matched term is $-2g^2 I_1\operatorname{tr}Q_{\rm adj}+g^4 I_2\operatorname{tr} Q_{\rm adj}^2$ in the action. In two colors the independent $\operatorname{tr}S^2$ coefficient is zero. With enhanced symmetry the last two terms combine into $3(\operatorname{tr}K)^2/4+\operatorname{tr}K_{\rm tl}^2$ since $K=2D_{\rm tl}+\operatorname{tr}S\,1_2$.

Indeed the completeness relation
$$
    \sum_a(T_a)_{ij}(T_a)_{kl}
        =\tfrac12(\delta_{il}\delta_{jk}-\delta_{ij}\delta_{kl}/N)
$$
gives
$$
 \begin{aligned}
 4\sum_{a,b}\operatorname{tr}(A T_a T_b)\operatorname{tr}(B T_b T_a)
   &=\frac{N^2-2}{N}\operatorname{tr}(AB)
                     +\frac{\operatorname{tr}A\operatorname{tr}B}{N^2},\\
 4\sum_{a,b}\operatorname{tr}(A T_a T_b)\operatorname{tr}(B T_a T_b)
   &=(1+1/N^2)\operatorname{tr}A\operatorname{tr}B
                     -2\operatorname{tr}(AB)/N.
 \end{aligned}
$$
Use the first on equal blocks and the second twice on the mixed pair. Reversal in the dual generator product is necessary for (2). The last term of (2) is exactly $N\|\mu\|^2$.

## 4. Kernel of testing on D-flat backgrounds

Now impose exchange symmetry $A\leftrightarrow B$ on the balanced real quartics. The four candidates can be taken as
$$
      U=(\operatorname{tr}S)^2,\quad V=\operatorname{tr}(S^2),
      \quad W=(\operatorname{tr}D)^2,\quad Z=\operatorname{tr}(D^2).
$$
For $f=1$ the only relation is $U+W=V+Z$ by the rank-one identities and independence in section 2. The complete restriction test on this space is

| Matter | Dimension before restriction | Image dimension | Kernel basis |
|---|---:|---:|---|
| $f=1$ | 3 | 1 | $W,Z$ |
| $2\le f<N$ | 4 | 2 | $W,Z$ |
| $f\ge N$ | 4 | 3 | $Z-W/N$ |

If $f<N$ then $D=b1_N$ forces $b=0$, since either nonzero sign makes one matrix invertible. Conversely every $S\ge0$ of rank at most $f$ is attained with $A=B=S$. Rank one gives $U=V$ and rank two separates these. For $f\ge N$ all $S>|b|1_N$ are possible with $D=b1_N$. Thus the only relation upon restriction is $Z=W/N$. In the exceptional $N=f=2$ case the extra unbalanced quartics, if allowed, are separated by varying the phase at nonzero determinant. For the enhanced two-color space $K_{\rm tl}=0$ is precisely D-flatness, hence $\operatorname{tr}K_{\rm tl}^2$ generates the one-dimensional kernel.

There is a uniform algebraic control of this ambiguity. On every field, each fixed element $J$ of the indicated kernel obeys
$$
                |J|\le C_{J,N}\|\mu\|^2 .                          \tag{3}
$$
For $f<N$ the maximum eigenvalue of $D$ is nonnegative and the minimum nonpositive, by testing on the kernels of $B,A$ respectively. Thus $|\operatorname{tr}D|/N\le\|D_{\rm tl}\|_{\rm op}$ and $Z\le(N+1)\operatorname{tr}D_{\rm tl}^2$. The full-rank and enhanced cases follow from their single kernel generators. The same test at weight two leaves only the common mass after exchange, and a nonzero D-flat field detects it.

In particular an addition $g^4 J(\phi)$ to the matched **action** cannot affect the leading normalized fixed-box weak-coupling laws in [Stability](sqcd_stability.md) and [Limits](sqcd_limits.md). To see this put $v=g\phi$. Its magnitude after summation is at most $C\sum_x\|\mu(v_x)\|^2$ by (3). The original exponent has the negative term $-\sum_x\|\mu(v_x)\|^2/(2g^2)$. For sufficiently small $g$, absorb $e^{|J|}$ by half of that term. The inequality $|e^{-J}-1|\le |J| e^{|J|}$, with $J$ now the sum, gains a further $O(g^2)$ after using half of the remaining term. The resulting moments and insertions of polynomially bounded minors are bounded in the same reference units by [the tube estimates](sqcd_tubes.md) and Stability sections 2–4. The positive lower bound there therefore persists. This proves a fixed-box $O(g^2)$ comparison in absolute integral divided by the original partition function, also with fixed moments of $v$, $\mu(v)/g$, the scaled covariant difference and plaquette. There is no uniformity in the increasing volume in this assertion. A coefficient of arbitrary sign can spoil stability at large $g$. If one wants the all-$g$ integrability conclusion of Stability it suffices, for instance, to keep the added quartic nonnegative.

This identifies precisely what the D-flat comparison determines in the exchange-even scalar channel. The off-flat choice (2) is one definite prescription. Supersymmetry Ward identities involving independent sources must still be checked. D-flat tests alone cannot distinguish the last column of the table, the derivative coefficients, or the Yukawa vertices.
