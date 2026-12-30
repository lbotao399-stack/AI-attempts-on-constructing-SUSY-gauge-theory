# Proof of the finite odd witnesses

[Main results](README.md) · [Lean statements](AllOdd.lean) · [Gap](OddGap.lean) · [Dependencies](RUN.md)

## Physical operator and representatives

Write $M=N^2$, $\theta=2\pi/M$, $q=\exp(-i\theta)$ and $F_{ij}=$ `fluxM l i j`. Use bit order $01,02,03,12,13,23$. For an odd label, `integralPf_eq` gives $F_{01}F_{23}-F_{02}F_{13}+F_{03}F_{12}=1$. We keep that particular integral lift, including its signs. The Cartan supplier defines the fundamental link $\operatorname{diag}(e^{-is_i},e^{is_i})$ by
$$
s_i(x)=\frac{\alpha_i}{2N}+\frac{\pi}{N^2}
\left(\sum_{j<i}F_{ji}x_j-N[x_i=N-1]\sum_{j>i}F_{ij}x_j\right).
$$
Coordinates run from zero to $N-1$. The corrected face includes the external sign on simultaneous wraps. Its fundamental chord is strictly below $1/120$ for $N\ge20$, and `magnetic_cap` gives the adjoint cap $1/60$. Each of the four signed forward shifts includes $-1$ when the corresponding coordinate wraps. The first charge sees $e^{-2is_i}$. On that line the shifts obey
$$
 T_i T_j=q^{F_{ij}} T_j T_i,\qquad T_i(\alpha)=e^{-i\alpha_i/N}T_i(0).
$$
At zero offset, the $N$th power contains both the AP sign and a winding phase. The $M$th power is identity by evenness. The proofs use `magnetic_shift`, `site_period`, [TwistSigned](TwistSigned.lean) and [SignedOffset](SignedOffset.lean).

Set $L_i=1-\operatorname{Re}T_i$, $d_i=(T_i-T_i^\dagger)/2$, $L=\sum L_i$ and $\Gamma=\gamma_0\gamma_1\gamma_2\gamma_3$. Here operator real part means Hermitian part. On the actual first charged frame,
$$
 A=L-I+\sum_i\gamma_i d_i,\quad H=\Gamma A,\quad
 D=(I+\Gamma\operatorname{sign}H)/2,\quad E=D^\dagger D.
$$
These use Wilson mass one and the half-overlap convention. The chiral index is $\operatorname{Tr}\Gamma(1-D)$, equal to the dimension of positive-grade zero modes minus the dimension of negative-grade zero modes. These definitions fix the signs below.

## Exact changes of coordinates

| Bits | Family size | Positive oriented edges in the displayed order |
|---|---:|---|
| `100001`, `010010`, `001100` | 3 | Earlier matching theorem with the signed lift |
| `110001` | 12 | $01,02,23$ |
| `111001` | 12 | $01,02,30,23$ |
| `111111` | 1 | $01,02,03,12,13,23$ |

For each of the middle 24 labels, [ShearPerm](ShearPerm.lean) checks a signed permutation $(p,\sigma)$ with $\sigma_i=\pm1$ sending the integral form to its displayed representative. In particular,
$\sigma_i\sigma_j F_{p(i)p(j)}=F^{\rm rep}_{ij}$ over **integers**. The triangle uses $30$ because its $03$ entry is negative. The table also carries a certificate by reducing to the identity with quarter turns. [SpinTurn](SpinTurn.lean) and [SpinIso](SpinIso.lean) lift the rotations to unitaries commuting with grading. Reversing a shift changes the sign of $d_i$ and leaves $L_i$ alone. Negating its gamma simultaneously preserves its entire Wilson increment. Reordering the increments leaves their sum unchanged.

At zero offset [TwistClock](TwistClock.lean) and [TwistChange](TwistChange.lean) construct site intertwiners from common clock coordinates. For path shifts $(U,V,C,T)$, replace $C$ for the clock construction by $S=V^\dagger C$. Then $(U,V,S,T)$ has two Weyl pairs and commuting cross pairs, with $M$th powers one. The column construction in the matching supplier gives the two $M$-cycles, with $M^2=N^4$ orthonormal columns. Recover $C=VS$ after constructing the site intertwiner. In a triangle first replace $T$ by $VT$ and undo that step after the comparison. This removes the $30$ phase because the $01$ and $03$ phases are opposite. All inserted products in these two steps have commuting factors. The site and spin unitaries combine in [TwistTensor](TwistTensor.lean). At general offset the target changes to $\delta_i=\sigma_i\alpha_{p(i)}$. This lets [SignedCounts](SignedCounts.lean) transport kernel dimension as well as index. None of these statements compares a gauge integral between distinct labels.

## Index transfer through a change of Wilson kernel

For the path itself, the operator of the frame $(U,V,V^\dagger C,T)$ is unitarily equivalent to the matching operator at zero offset. The *physical* path instead has the increment with $C$. We compare their indices without asserting isospectrality. [ShiftDifference](ShiftDifference.lean) proves
$$
 (H_1-H_0)^2=2L_1
$$
for this insertion and for the triangle step. Their common unchanged direction is $V=T_1$. Indeed, the changed hop has difference $X=(V^{\pm1}-I)T_i$. Normality and the commuting gamma reduce the squared Wilson difference to $X^\dagger X$. The unaltered direction gives $\operatorname{Re}(\Gamma H_j)\ge L_1-I$ at both endpoints.

For $H(t)=(1-t)H_0+tH_1$ the exact identity is
$$
 H(t)^2=(1-t)H_0^2+tH_1^2-t(1-t)(H_1-H_0)^2 .
$$
An endpoint bound $H_j^2\ge(4/5)I$ gives $H(t)^2\ge (4/5)I-L_1/2$. Combining the real-part estimate with
$\operatorname{Re}(\Gamma H(t))/2\le I/8+H(t)^2/2$
gives $H(t)^2\ge (7/60)I$. The proof is [PencilGap](PencilGap.lean). This lower bound suffices for invertibility but falls below the source `Safe` threshold. [PencilNewton](PencilNewton.lean) proves that $(H(t)+H(t)^{-1})/2$ stays in the safe band by the spectral inequalities $7/60\le x^2\le256$. The endpoint signs are unchanged exactly. [PencilTrace](PencilTrace.lean) shows continuity and integrality of the sign trace. Since $\Gamma(1-D)=(\Gamma-\operatorname{sign}H)/2$, the endpoint indices agree. The auxiliary path need not consist of gauge fields.

The earlier matching theorem has charged index $-1$. [PathIndex](PathIndex.lean) and [TriangleIndex](TriangleIndex.lean) now give $-1$ at zero offset. The original `charged_holonomy` propagates that index along each continuous safe Cartan family. No kernel count is inferred by continuity.

### Complete graph

For `111111` the same replacement $C\mapsto V^\dagger C$ removes both $02$ and $23$, leaving the lifted form of `101110`. The product now has **noncommuting** factors. First, without compensation its $M$th power would be $-I$. Put $\alpha_2=\pi/N$, all other offsets zero, so that the charged hop gains $p=\exp(-i\pi/M)$ with $p^2=q$. For $YX=p^2XY$,
$$
 (pXY)^k=p^{k^2}X^kY^k .
$$
At $k=M$ the extra factor is one. [KSitePower](KSitePower.lean) and [KSiteEquiv](KSiteEquiv.lean) use the restored period to intertwine the changed frame with the actual reduced one at zero offset.

Second, writing $U=V^\dagger$ and $X=(U-I)T_2$, one has $XX^\dagger=2L_1$ and
$$
 X^\dagger X-XX^\dagger=-(Y+Y^\dagger),\qquad
 Y=T_2^\dagger(UT_2-T_2U).
$$
The charged commutator costs at most $1/60$. [KDiffGram](KDiffGram.lean) controls the spin projection of this defect and gives $(H_1-H_0)^2\le2L_1+I/30$. This adds at most $I/120$ to the interpolation loss. The $9/10$ endpoint bounds proved here exceed the required $97/120$. [KDiffGap](KDiffGap.lean) recovers the same $7/60$ interior bound. [KIndex](KIndex.lean) obtains the physical index at the chosen offset and then everywhere by `charged_holonomy`.

## Excluding additional pairs on the physical operator

### Magnetic scalar floors

For a positively oriented edge define $K_{ij}=i[d_i,d_j]$ and $C_i=1-L_i$. The Weyl identity in the earlier `theta_spin_rules` gives
$$
 K_{ij}=\tan(\theta/2)(C_iC_j+C_jC_i).
$$
The earlier anticommutator bound for $L_i,L_j$ and $0<\theta\le0.016$ give
$$
 K_{ij}\ge 0.995\theta I-0.02(L_i+L_j).
$$
The Gram square of $d_i+i d_j$ implies $K_{ij}\le2(L_i+L_j)$, so each active edge gives $L_i+L_j\ge0.49\theta I$. The $01$ and $23$ conclusions add to $L\ge0.98\theta I$ even when other directions do not commute. See [MagneticUncertainty](MagneticUncertainty.lean).

On the complete graph this floor alone loses the strict separation. Write $A_0=d_0$, $B_0=d_1$, $C_0=d_2$, $D_0=d_3$ for this calculation and $G(X)=X^\dagger X$. With $c=7/5$, the sum
$$
 G(cA_0+i(B_0+D_0))+G(cC_0+i(D_0-B_0))+
 (G(A_0)+G(C_0))/25
$$
equals $2\sum_i G(d_i)-c(K_{01}+K_{03}+K_{12}+K_{23})$. Using $G(d_i)=2L_i-L_i^2\le2L_i$ gives $4.056L\ge5.572\theta I$, hence $L\ge1.37\theta I$. The auxiliary squares in [MixedGram](MixedGram.lean) and [MixedFloor](MixedFloor.lean) implement this estimate without changing the Wilson operator.

### Spin correction and positive chirality

Write $J_{ij}=i\gamma_i\gamma_j$, $P_{ij}=(I+J_{ij})/2$ and
$$
 B_{ij}=I+\operatorname{Re}((C_i+\gamma_i d_i)J_{ij}(C_j-\gamma_j d_j)).
$$
Each $B_{ij}$ lies between zero and $2I$. The earlier `theta_correction` costs $1.02\theta I$ per active pair and gives a positive term $\theta B_{ij}$. Commuting pairs contribute nonnegative terms. Thus $H^2\ge(1-b\theta)I+\theta B$ with $B$ the sum of the retained $B_{ij}$ and $P$ the corresponding sum of $P_{ij}$. For the path we drop the third positive term. On the other two families we keep all active edges. This proves the endpoint margins used above.

| Frame | Retained edges | $b$ | $a$ | $B\le mI$ | $L/\theta\ge kI$ | Positive-grade floor for $P$ |
|---|---|---:|---:|---:|---:|---:|
| Path | $01,23$ | 3.06 | 1.56 | 4 | 0.98 | 1 |
| Triangle | $01,23,02,30$ | 4.08 | 2.08 | 8 | 0.98 | 1.29 |
| Complete | All six upper edges | 6.12 | 3.14 | 12 | 1.37 | 2 |

For $0\le x\le m$ one has
$(1-a\theta+0.49\theta x)^2\le 1-b\theta+\theta x$
since $\theta a^2+b\le 2a$ and $0.49m\le 2a$. Spectral calculus on $B$, followed by the earlier `square_compare`, gives $|H|\ge(1-a\theta)I+0.49\theta B$. This works without commutation between $B$ and $H$. Then the exact half-overlap sandwich gives
$$
 64E\ \ge\ |H|+\Gamma|H|\Gamma+A+A^\dagger
 \ \ge\ 2L-2a\theta I+0.49\theta(B+\Gamma B\Gamma).
$$
On positive grading, $P_{01}+P_{23}=I$ and $P_{03}+P_{12}=I$. For the triangle, $J_{02}$ and $J_{30}$ anticommute and square to identity, giving $P_{02}+P_{30}\ge0.29I$. For the complete graph the two remaining selectors are nonnegative. See [ShearTriangleSpin](ShearTriangleSpin.lean) and [KSpinSelector](KSpinSelector.lean).

For the path, [ShearForm](ShearForm.lean) gives $B\ge1.8P-18L$. Both $P$ and $L$ are grading invariant. On the other two families [KSpinAverage](KSpinAverage.lean) first pairs each term with its grading conjugate. In detail, set
$$
 X=C_i-\gamma_i d_i+J_{ij}(C_j-\gamma_j d_j),\qquad Y=\Gamma X\Gamma.
$$
Then $G(X)=2B_{ij}$ and $X+Y=2(I+J_{ij}-L_i-J_{ij}L_j)$. Expand $G(X-I-J_{ij})+G(Y-I-J_{ij})\ge0$. The remaining bound uses positivity of the conjugate of $L_i+L_j$ by $I-J_{ij}$. This gives
$B_{ij}+\Gamma B_{ij}\Gamma\ge4P_{ij}-4(L_i+L_j)$.
Every coordinate occurs at most three times, so $B+\Gamma B\Gamma\ge4P-12L$. This averaging step improves the initial [triangle estimate at side 54](TriangleWitness.lean) to all even sides from 20 in [AllBlocks](AllBlocks.lean). The initial argument and its strict compiler check are preserved.

Substituting the table gives the following lower bounds for $\langle E\rangle/\theta$ on unit vectors of positive chirality. The decimal numbers are exact rationals.

| Frame | Worst-endpoint expression | Lower bound used |
|---|---|---:|
| Path | $((2-17.64\cdot0.016)0.98+1.764-3.12)/64$ | $1/200$ |
| Triangle | $((2-5.88\cdot0.016)0.98+1.96\cdot1.29-4.16)/64$ | $1/400$ |
| Complete | $((2-5.88\cdot0.016)1.37+1.96\cdot2-6.28)/64$ | $1/400$ |

### From one chiral bound to the count and gap

Consequently no positive-grade zero remains. The signed index $-1$ forces one negative-grade zero. The other charged line has the same kernel dimension by the Majorana transpose pairing. The neutral four-AP line has zero kernel. This gives full dimension two. The original oriented Pfaffian has precisely one zero pair. [PathWitness](PathWitness.lean) and [AllOdd](AllOdd.lean) use the original coefficient and support criteria without dividing by a partition.

The quantitative claim also follows on the whole first-line kernel complement. For an $E$ eigenvector $v$ of eigenvalue $r<\theta/400$, both $v$ and $Dv$ lie in that eigenspace. The positive-grade part must vanish, since $E$ commutes with grading. Thus $\Gamma v=-v$ and $\Gamma Dv=-Dv$, giving $D^\dagger v=Dv$. The GW circle then implies $Dv=rv$, so $rDv=Dv$. As $r<1$, this gives $Dv=0$. [CompanionMode](CompanionMode.lean) and [CompanionGap](CompanionGap.lean) prove this and lift it by spectral projection. [OddGap](OddGap.lean) transports the positive-grade inequality by the signed spin and site maps. On the three matchings it weakens the previous $\theta/128$ bound. The conclusion concerns each actual, finite witness separately.
