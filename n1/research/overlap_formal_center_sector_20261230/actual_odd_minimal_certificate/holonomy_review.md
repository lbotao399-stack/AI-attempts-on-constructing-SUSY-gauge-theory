# The three perfect matchings at arbitrary holonomy

Take side $N=20$, all four AP seams, charge column $(0,0)$ and the half-overlap normalization of the Cartan witness. Write $A=W.H0$, $H=\Gamma A$, $R=|H|$ and $D=(I+AR^{-1})/2$. The result for each of the three matchings is
$$
 \dim\ker D=1,\qquad \operatorname{lineIndex}=-1
 \quad\text{for every }\alpha\in\mathbb R^4.
$$
The full adjoint nullity and signed chiral difference are $2$ and $-2$. The ingredients used below are the scalar ground and gap in planes.md, the Wilson form estimate in form_bound.md, and the zero-offset trial bound for the first matching. This is a finite mathematical argument. Run **python3 -I -B holonomy_review.py** for independent exact checks of the finite signs and rational comparisons.

## Three common coordinates

The definitions upperM and fluxM in MagneticLift.lean use the bit order $01,02,03,12,13,23$. The nonzero upper entries, ordered Clifford matrices after the scalar reduction, and spin unitaries are

| Label | Signed pairs | Ordered Clifford matrices $\beta$ | $S$ |
|---|---|---|---|
| 100001 | $+01,+23$ | $(\gamma_0,\gamma_1,\gamma_2,\gamma_3)$ | $I$ |
| 010010 | $-02,+13$ | $(-\gamma_0,\gamma_2,\gamma_1,\gamma_3)$ | $R_{12}$ |
| 001100 | $+03,+12$ | $(\gamma_0,\gamma_3,\gamma_1,\gamma_2)$ | $R_{12}R_{13}$ |

Here $R_{ij}=\gamma_0(\gamma_i-\gamma_j)/\sqrt2$. Conjugation by the unit vector $(\gamma_i-\gamma_j)/\sqrt2$ fixes it and negates the orthogonal complement. Composing with conjugation by $\gamma_0$ flips axis zero and interchanges $i,j$, fixing the last axis. Thus $\beta_k=S\gamma_kS^\dagger$ as listed, and $S\Gamma S^\dagger=\Gamma$ since each $R_{ij}$ is even. The signed lift and the order of the factors in the third row are important.

Put $\theta=2\pi/400$, $q=e^{-i\theta}$, $Ue_n=q^n e_n$, $Ve_n=e_{n+1}$. For an upper entry $M_{ij}=s\in\{1,-1\}$, $i<j$, put $x=x_i$, $y=x_j$. Use the following columns, periodically indexed modulo 400,
$$
 w_{s,n}(x,y)=20^{-1/2}\,[\,y+n\equiv10\pmod{20}\,]\,
 q^{s(nx+200\lfloor(y+n)/20\rfloor)}.
$$
These are the columns of planes.md for $s=1$ and their complex conjugates for $s=-1$. In either case the change of basis is **complex linear** in the expansion coefficients. The signed phases of the forward shifts at zero holonomy are $q^{(200-20sy)[x=19]}$ and $q^{sx+200[y=19]}$. On these columns the shifts have matrices $U^s,V$. The checker tests both AP wraps, including the last column. The columns are normalized and orthogonal because the first unitary has distinct eigenvalues $q^{sn}$. Reordering coordinates and tensoring the two plane bases therefore gives a unitary on all $400^2$ scalar sites. Each plane acts on its own factor.

The formula for angle in CartanPhase.lean and the charge character in CartanColor.lean multiply each original shift by $e^{-i\alpha_i/20}$. For $s=-1$ replace the first phased shift $e^{-i\alpha_i/20}U^\dagger$ by its adjoint $e^{+i\alpha_i/20}U$ and replace $\gamma_i$ by $-\gamma_i$ in the Wilson expression. This preserves $A$ exactly since the Laplacian term is even and the difference term is odd under adjunction. In either sign the canonical ordered shifts are now
$$
  e^{-is\alpha_i/20}U,\qquad e^{-i\alpha_j/20}V.
$$
Conjugating the spin matrices by $S^\dagger$ gives the usual gamma order and grading, with no residual spin rotation in the scalar shifts. Thus every row reduces at zero offset to the same charged Wilson and overlap matrices. At general offsets the canonical scalar phases vary independently. The polar functional calculus respects the unitary changes of basis.

## Reduction of arbitrary real phases

On one canonical plane $UV=qVU$. Conjugating **on the left by** $C=U^aV^b$ and on the right by $C^\dagger$ sends $U$ to $q^{-b}U$ and $V$ to $q^aV$. For initial phases $e^{-i\xi},e^{-i\zeta}$ choose $b$ nearest to $\xi/\theta$ and $a$ nearest to $-\zeta/\theta$. Then the two remaining phase angles $\xi-b\theta,\zeta+a\theta$ lie in $[-\pi/400,\pi/400]$. Either nearest integer works at ties. The two conjugations on distinct tensor factors commute and leave spin fixed. The choice need not be continuous. The source index theorem is applied to the original continuous field family.

Write $L_\delta$ for the total scalar Laplacian in these centered coordinates. For a unitary $T$ the one-direction form at offset $\delta$ is $\tfrac12\|(I-e^{-i\delta}T)w\|^2$. Use $x=(I-T)w$, $y=(1-e^{-i\delta})Tw$ and
$$
 \|x+y\|^2\ge0.9\|x\|^2-9\|y\|^2,\qquad
 |1-e^{-i\delta}|\le|\delta|.
$$
The first bound follows from the nonnegativity of $\|x/\sqrt{10}+\sqrt{10}y\|^2$. Thus
$$
 L_\delta\ge0.9 L_0-18(\pi/400)^2 I
          \ge0.9 L_0-0.0012 I.
$$
Here $18(22/2800)^2<0.0012$. In particular the comparison refers to the conjugated Laplacian, and the distinguished ground vector in original coordinates can depend on the offsets.

## Uniform complementary bound and sign

Let $g$ be a normalized **exact** scalar ground vector of the unphased two-plane Laplacian. This $g$ is distinct in purpose from the truncated Gaussian trial. Put $P=gg^\dagger$, $u=g\otimes e_2$, and $p=\operatorname{diag}(1,1,0,2)$ on spin, with zero-based indices as in SpinSelector.lean. The plane gap gives $L_0\ge0.0156 I+0.015(I-P)$ on scalar sites. For a unit spinor $w\perp u$, its scalar ground component has no spin-two entry, so $\langle P\otimes I\rangle_w\le\langle I\otimes p\rangle_w$. Suppress the spin and site identity factors below and write $p_w=\langle p\rangle_w$. Then
$$
 \langle L_\delta\rangle_w \ge
 \max\{0.01284,\ 0.02634-0.0135p_w\}.
$$

The centered shifts have the same Weyl relations. The spin-sensitive estimate gives $R\ge0.983I+0.007p-0.014L_\delta$. Both $p$ and $L_\delta$ commute with $\Gamma$. With $V_A=AR^{-1}=\Gamma\,\operatorname{sign}H$, one has $V_ARV_A^\dagger=\Gamma R\Gamma$. Normality of $D$ and $R\le16I$ give
$$
 64 D^\dagger D\ \ge\ 4DRD^\dagger
 = R+\Gamma R\Gamma+A+A^\dagger
 \ \ge\ -0.034 I+0.014p+1.972L_\delta.
$$
For example $\|A\|\le1+4(2+1)=13$ suffices for the upper bound. The lower scalar bound on this hyperplane decreases up to $p_w=1$ and increases thereafter. Its minimum is
$$
 -0.034+0.014+1.972(0.01284)=0.00532048.
$$
Consequently $\langle D^\dagger D\rangle_w\ge33253/400000000=0.0000831325$. The threshold $0.00008$ works uniformly. This calculation alone does not furnish a uniform $0.0001$ threshold. No two-dimensional kernel can avoid the hyperplane, so the nullity is at most one at every offset.

At zero offset the trial with $c=63/64$ has normalized sum of squared residuals strictly below $0.00001$. Completing squares in $R-cI$ and $\Gamma(R-cI)\Gamma$ bounds this sum below by $8c\langle DRD^\dagger\rangle\ge4c\langle D^\dagger D\rangle$ since $R\ge I/2$. Thus the trial energy is strictly below $0.00008$. The argument of GWOne.lean gives nullity exactly one at zero for all three rows. Every positive-chirality spinor is perpendicular to $u$, since $\Gamma e_2=-e_2$. The complementary bound excludes any positive-chirality zero. Thus charged_split in ChargedIndex.lean and the plus-minus convention of lineIndex in CartanTrace.lean give line index $-1$ at zero.

For each label separately, charged_holonomy in HolonomyIndex.lean transports this signed index to all real offsets using magnetic_cap along the original family. Together with nullity at most one, charged_split gives charged nullity exactly one everywhere. Equivalently charged_parity and the upper bound suffice for the count alone. Finally magnetic_count and charged_chiral_difference give adjoint nullity $2$ and chiral difference $-2$. This argument concerns these explicit field families at side 20. It supplies no uniform statement for the other 25 odd labels or all supported fields, and no equality of integrated flux-sector partition functions.
