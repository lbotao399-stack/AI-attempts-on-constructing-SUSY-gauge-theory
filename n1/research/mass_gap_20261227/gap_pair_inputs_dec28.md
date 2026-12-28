# The centered chiral pair in the actual lattice integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Task overlap-adjoint-20261205, inputs to U02 and U14–U15 of U1.
Input ac9662850e4fc5b3be2cd29f897c1425017309d0.
Output in this file and [XuGap](../mass_gap_formal_20261227/XuGap).
Research only. No grade change.

We give an exact **if and only if** criterion for a strictly positive
undivided separated plus pair at any fixed even lattice size, including
the primary antiperiodic ensemble A and the single magnetic sheet P.
The Berezin coefficient and contact signs are derived before integration.
We use only the actual massless matrix on the nonzero gauge density.
No assumption about the number or chirality of its zeros enters the
selection rule. The criterion still requires a field satisfying the test.

| Source at input | Blob | Use |
|---|---|---|
| [Lattice](gap_lattice_inputs_dec28.md) | cee20e00f962412bf950f97de2cc20247f74a82b | Slots, charges, orientations, A |
| [Magnetic](gap_magnetic_inputs_dec28.md) | 94f95dac8c475b25386e8d915a55026a9ed8bd21 | P including its denominator |
| [Words §§1–3](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md) | 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 | Centered letters |
| [Local mass §1](../overlap_adjoint_20261205/local_mass_spurion_full_sources.md) | f147a4b3a61fe622be2d04e432dcf75577bb3149 | Auxiliary Gaussian convention |
| [Separation](../overlap_adjoint_20261205/chiral_bilinear_separation_law.md) | 8293366e08570ef85a84c8eb35f9a8f85281594c | Pair comparison |
| [Pair §1](gap_twisted_pair_dec27.md) | 0f4334c04f2629329b591f6da73ff810f4751549 | (2)–(4) and order of limits |
| [Band](gap_twisted_band_dec27.md) | e176c6c964288af87196c09aca8254ffd5346b38 | Proposed magnetic component |
| [ActualAuxiliaryPatch](../mass_gap_auxiliary_matching_20261228/ActualAuxiliaryPatch.lean) | 87562da4743e53da0fcb6309436a68f27831d0b8 | Indicator comparison used in §5 |

## 1. Two independent spin pairs

Use side $n>0$ even **at the cutoff**. A line $p=(x,h,a)$ has two spin
slots, site $x$, chirality label $h$ (zero means plus) and one adjoint
colour $a$. The charge on it is $c_p J$ with $J_{01}=1$, $J_{10}=-1$,
zero diagonal and $c_p=-1$ on plus. Let $Q(r)$ act by the real scalar
$r_p$ on each line and put $M=Q(m)$ with $m_p=1-r_p^2$. Write
$$
 F(r)=\operatorname{Pf}_{\rm or}\bigl(C[1+Q(r)(D-1)Q(r)]\bigr),
 \qquad A(m)=D+M(1-D).
 \tag{1}
$$

Here $D$ obeys $D^TC=CD$, commutes with the quaternionic real structure,
satisfies $\|D-1\|\le1$, and satisfies
$D\Gamma+\Gamma D=2D\Gamma D$. These four facts follow for A and P
where the face product is nonzero. Charge symmetry and reality survive
the dressing. When $|r_p|\le1$ for all $p$, the dressed matrix still
lies in the closed unit ball about one. The oriented Pfaffian proof
of Lattice therefore gives $F(r)\ge0$, including at the singular
endpoints. Moving one diagonal around the determinant gives
$F(r)^2=\det A(m)$.

Write $F_0,F_p,F_q,F_{pq}$ for no, first, second and both lines set to
$r=0$, all others at one. Use two distinct plus lines. In $m_p$ the
expression is affine. Indeed the congruence scaling one line by $s$
has determinant $s^2$. The correction to the scaled skew form is
$(1-s^2)c_p J$ in that line. It enters a Pfaffian at most linearly
and its coefficient is independent of $s$ by congruence for $s\ne0$
and continuity at zero. Iterating on the two lines at a common
$m_p=m_q=t\in[0,1]$ gives
$$
 F(t)=a+bt+ct^2,\qquad
 a=F_0,\quad b=F_p+F_q-2F_0,\quad c=F_{pq}-F_p-F_q+F_0 .
 \tag{2}
$$

[PairDiagonal](../mass_gap_formal_20261227/XuGap/PairDiagonal.lean),
[PfaffianAffine](../mass_gap_formal_20261227/XuGap/PfaffianAffine.lean),
[LineCharge](../mass_gap_formal_20261227/XuGap/LineCharge.lean),
[LineMass](../mass_gap_formal_20261227/XuGap/LineMass.lean),
[PairDressing](../mass_gap_formal_20261227/XuGap/PairDressing.lean),
[PairContacts](../mass_gap_formal_20261227/XuGap/PairContacts.lean).


## 2. Sign in the original ordered word

The mixed coefficient $c$ is the product of the two centered bilinears.
To check this without extending the scalar hypothesis of Local mass to
a colour-dependent source, expand just these two letters directly.
For each plus line the auxiliary block in
$\exp(-\chi^TC\chi/2)/\operatorname{Pf}(-C)$ gives normalized expectation
$-1/c_p$ on $\chi_0\chi_1$ and zero on each odd slot. The blocks are
independent. Thus the auxiliary average of $c_p X_0X_1$ is
$c_p\lambda_0\lambda_1-1$, with $X=\lambda+\chi$. In the product at
distinct lines one can take those two averages separately since both
blocks are even.

Let $I_2(p)$ and $I_4(p,q)$ be the **undivided** original two- and
four-slot insertions in the order $p_0,p_1$ and $p_0,p_1,q_0,q_1$.
At a marked line the dressed skew matrix splits off its charge block.
Bringing whole pairs to the front has sign one in paired order.
The conversion to the prescribed original ordering is included in the
oriented row determinant. Products of the two split Pfaffians have
the sign fixed by simultaneous unit charge blocks, then by polynomial
continuation at a singular complementary block. This yields
$F_p=-I_2(p)$ and $F_{pq}=I_4(p,q)$. In particular
$$
                c= I_4(p,q)+I_2(p)+I_2(q)+F_0 .
 \tag{3}
$$
This ordered identity is checked in Lean. The preceding interpretation
of the two-slot auxiliary integral is the elementary calculation here.

The site insertion $\mathsf M_+=X^T C P_+ X/2$ sums over the three
plus colours. Under arbitrary site gauge change the two slots of a
colour rotate by the same real orthogonal matrix. Multilinearity
of the oriented row insertion followed by summing that colour gives
a Kronecker delta. Apply this at each of the two sites, including the
terms with only one marked line. The colour sums of (3) are gauge
invariant on disjoint supports.

[PfaffianSplit](../mass_gap_formal_20261227/XuGap/PfaffianSplit.lean),
[LineOrdering](../mass_gap_formal_20261227/XuGap/LineOrdering.lean),
[RawPairInsertion](../mass_gap_formal_20261227/XuGap/RawPairInsertion.lean),
[CenteredRows](../mass_gap_formal_20261227/XuGap/CenteredRows.lean),
[GaugePairWord](../mass_gap_formal_20261227/XuGap/GaugePairWord.lean),
[GaugePairRows](../mass_gap_formal_20261227/XuGap/GaugePairRows.lean),
[GaugeSitePair](../mass_gap_formal_20261227/XuGap/GaugeSitePair.lean).


## 3. Selection without an assumed index

Put $H=\Gamma(1-2D)$, $R=3-H$, $L=3+\Gamma$. The two identities
$DH=-\Gamma D$ and $(1-D)H=\Gamma(1-D)$ give $H^2=1$ and
$A(m)R=LA(m/2)$ for marks supported on plus. Thus
$$
 F(t)^2\det R=\det L\,F(t/2)^2,\qquad \det L\ne0 .
 \tag{4}
$$
Nonnegativity gives $F(s/2)F(t)=F(t/2)F(s)$ without dividing by a
value of $F$. At $a\ne0$ use $s=0$ to force $b=c=0$. At $a=0$ use
$s=1/2,t=1$ to get $bc=0$. Consequently $c\ge0$. If $c\ne0$ then
$F(t)=ct^2$, $16\det R=\det L$, and $A$ with both unit marks is
invertible.

Set $T=(1+H)/2$ and $B=(1-\Gamma)/2$. For a projection $S$,
$\det(1+S)=2^{\operatorname{rank} S}$ by splitting its range and
kernel. From $R(1+T)=L(1+B)=4$ we obtain
$\operatorname{rank}T=\operatorname{rank}B+4$. Now $BA=DT$, so
$D$ maps the range of $T$ onto the range of $B$. If $Dv=0$ then
$D\Gamma v=0$ by GW and $A(\Gamma-1)v=0$ by the plus support.
Thus $\Gamma v=v=Tv$. Rank-nullity gives $\dim_{\mathbb C}\ker D=4$.

For a diagonal projector mark $M$, $Av=0$ implies $Mv=0$ and $Dv=MDv$.
Grade hermiticity and GW give
$\|Dv\|^2=\operatorname{Re}\langle v,Dv\rangle=0$. The converse is
immediate, hence $\ker A=\ker D\cap\ker M$. If $D$ has nullity four,
the vacuum and either single mark vanish by dimension. The two-line
value equals $c$. Therefore for distinct plus lines
$$
 c>0\quad\Longleftrightarrow\quad
 \dim_{\mathbb C}\ker D=4\ \text{ and }\
 v\mapsto(v_{p_0},v_{p_1},v_{q_0},v_{q_1})
 \text{ is injective on }\ker D .
 \tag{5}
$$
This derives purity as well. Neither nonzero vacuum density nor a
normalized propagator was used.

[ChiralDilation](../mass_gap_formal_20261227/XuGap/ChiralDilation.lean),
[DyadicDegree](../mass_gap_formal_20261227/XuGap/DyadicDegree.lean),
[ChiralSelection](../mass_gap_formal_20261227/XuGap/ChiralSelection.lean),
[ProjectionDilation](../mass_gap_formal_20261227/XuGap/ProjectionDilation.lean),
[ChiralSubspace](../mass_gap_formal_20261227/XuGap/ChiralSubspace.lean),
[FourDifference](../mass_gap_formal_20261227/XuGap/FourDifference.lean),
[PencilKernel](../mass_gap_formal_20261227/XuGap/PencilKernel.lean),
[MarkedCoordinates](../mass_gap_formal_20261227/XuGap/MarkedCoordinates.lean),
[PairSaturation](../mass_gap_formal_20261227/XuGap/PairSaturation.lean),
[PhysicalPairLaw](../mass_gap_formal_20261227/XuGap/PhysicalPairLaw.lean).


## 4. Separated tests and the Haar criterion

Take real $f,g\ge0$ with $f(x)g(x)=0$ at every site. Write $J(D;f,g)$
for the sum of (3) over $x,y,a,b$ with lines $(x,0,a),(y,0,b)$ and
weight $f(x)g(y)$. Diagonal sites have multiplier zero. The result is
nonnegative. Strict positivity holds exactly when (5) holds at one such
pair with $f(x)g(y)>0$. A useful sufficient check at nullity four is
that each profile separately detects every nonzero zero mode on its
positive plus slots. Indeed, choose a first line detecting some zero
mode. Pick a nonzero zero mode missed by that line, and a second line
detecting this latter mode. The mode and its quaternionic mate span the
two coordinates on any line where the mode is nonzero, and both vanish
on any missed line. Hence one can first prescribe the two coordinates
on the first line, then correct the second independently. Surjectivity
gives injectivity in dimension four.

For $b=\mathrm A,\mathrm P$ use $W_b$ for the actual gauge product and
$\mu$ for the Haar product with mass one. Put
$$
 V_b=W_b F_0,\quad I_b=W_b J(D_b;f,g),\qquad
 Z_b=\int V_b\,d\mu,\quad Y_b=\int I_b\,d\mu .
$$
Both densities are continuous and nonnegative. The earlier proofs give
$Z_b>0$. Since the measure is positive on nonempty open sets,
$$
 Y_b/Z_b>0\quad\Longleftrightarrow\quad
 \exists U,\quad W_b(U)>0\ \text{ and (5) holds on a positively weighted pair}.
 \tag{6}
$$
See the Lean theorem `PairBoundary.mean_pos_iff`.
One has $V_b I_b=0$ everywhere. In fact $J$ vanishes almost surely for
the normalized vacuum measure. Replacing the original numerator by a
vacuum expectation of $J$ would lose the whole contribution.

[SiteSaturation](../mass_gap_formal_20261227/XuGap/SiteSaturation.lean),
[PlusProfiles](../mass_gap_formal_20261227/XuGap/PlusProfiles.lean),
[PairGaugeLaw](../mass_gap_formal_20261227/XuGap/PairGaugeLaw.lean),
[PairBoundary](../mass_gap_formal_20261227/XuGap/PairBoundary.lean),
[MarkedHaar](../mass_gap_formal_20261227/XuGap/MarkedHaar.lean),
[KernelMate](../mass_gap_formal_20261227/XuGap/KernelMate.lean),
[KernelProfiles](../mass_gap_formal_20261227/XuGap/KernelProfiles.lean).


## 5. Quantitative finite patches and the bare scale

The original (unnormalized) autocorrelation attains its maximum at
one by $2ab\le a^2+b^2$ and Haar translation. The absolute doublet
trace is at most two. For the gauge factor and the full vacuum we get
$$
 0\le V_b\le W_b\le C_n(\beta)=
 \bigl[e^{|\beta|}\operatorname{linkCorrelation}(1)\bigr]^{6n^4}.
$$
Indeed $D^*+D=2D^*D$ implies $\|D\|\le1$. All powers lie in the unit
ball on which the absolute determinant is bounded in fixed dimension.
Taking powers eliminates that bound and yields $|\det D|\le1$.

For any continuous density $F\ge0$ put
$P(F,w)=\tfrac12 F(w)\mu\{U:F(U)>F(w)/2\}$.
Let $w_b$ be the prescribed flat field and $U$ a witness to (6). Set
$c=P(V_b,w_b)$, $d=P(I_b,U)$. Both patches are open, nonempty and
disjoint. Direct indicator comparison as in ActualAuxiliaryPatch gives
for **every** $z=e^{-u}>0$ at this size
$$
 0<zc\le zZ_b\le zC_n(\beta),\qquad
 0<zd\le zY_b,\qquad
 0<\frac{zd}{zC_n(\beta)}\le\frac{Y_b}{Z_b}.
 \tag{7}
$$
These are fine Haar bounds. They do not assert a terminal marginal
identity. For the bare scalar
$k=a_N^4h^{-2}L^{3N}/\prod_{j<N}\lambda_j$ of Pair (2),
positivity follows from positive inputs and
$Y_b(kf,kg)/Z_b=k^2Y_b(f,g)/Z_b$ exactly. This allows the cutoff
samples of the specified smooth profiles, including their common scale.

[OverlapDetBound](../mass_gap_formal_20261227/XuGap/OverlapDetBound.lean),
[PlaquetteCap](../mass_gap_formal_20261227/XuGap/PlaquetteCap.lean),
[HaarPatches](../mass_gap_formal_20261227/XuGap/HaarPatches.lean),
[PairPartitionCap](../mass_gap_formal_20261227/XuGap/PairPartitionCap.lean),
[PairBare](../mass_gap_formal_20261227/XuGap/PairBare.lean),
[CompensatedPair](../mass_gap_formal_20261227/XuGap/CompensatedPair.lean).


## 6. Verification and remaining work

All 36 linked modules compiled individually in dependency order under
Lean 4.19 with `lean -j2 --trust=0`. The project declaration audit
accepted 210 reports with only propositional extensionality,
classical choice and quotient soundness among their axioms.

These finite steps leave the following physical suppliers open.
To use (6), construct the charged witness with the exact cutoff
matrix and the specified supports. To get Pair (4) uniformly, control
the integration and transport giving the actual compensated marginal
and retain strictly positive lower bounds as the depth grows.
In particular the measures of the fine open patches in (7) may go to
zero. Neither the existence of a common reference transport obeying
Pair (2) nor transfer to the primary sector follows from scale
homogeneity. The physical limit and the spectral conclusion of U1
remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
