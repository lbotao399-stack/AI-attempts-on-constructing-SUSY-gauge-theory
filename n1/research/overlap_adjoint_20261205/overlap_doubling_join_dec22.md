# A single thermal join and the inverse seen by its exterior ends

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **44e04c2ee99f8c798e454329263b8c7051470a5d**.

## 1. The two orientations

Keep the original [measure and spin](measure_and_chiral.md) and
the [November half overlap](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64)
$D=(1+\Gamma\,\mathrm{sign}(H))/2$ with Hermitian Wilson kernel $H$
and chirality $\Gamma$. Time is antiperiodic, space and gauge links
periodic. At $0\le v\le1$ use $D_v=v+(1-v)D$ and the original positive
Majorana weight $p_v=|\det D_v|^{1/2}$. All configurations below are
admitted, with finite slice costs. The
[Wilson gap](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L128-L216)
is used on whole and reflected tori, as in
[the transfer (1)–(3)](plaquette_low_mode_count.md). In particular
$H^2\ge1/2$ there. No physical gap is assumed. Use the matrices
$T_X,b_X,W_X$ and weight $p_{XX}$ of
[mass increment (1)](overlap_length_increment_dec22.md) for a time
interval $X$ of length at least two, suppressing $v$ and including
$\sqrt{1-v}$ in $T_X$. The second copy in $XX$ is reversed.

Use the two unitaries of [thermal circle (2)](overlap_thermal_circle_dec20.md)
on the common boundary $E_+\mathcal H$,
$$
 \widehat Z_X=(2P_X-1)Q_{\rm H},\qquad
 \widehat R_X=\widehat Z_X+2\Delta_X,\qquad
 \Delta_X=-2\mathrm i E_+ W_X Q_{\rm H}.
$$
Here $P_X$ is the reflected resolvent projection, $Q_{\rm H}$ the
spectral sign, $E_\pm$ the eigenspace projections of the leg rotation
with spectral reflection in [boundary sign §§1–3](overlap_boundary_sign_dec20.md).
A circle of **any even** number $q$ of intervals of possibly different
lengths uses the signed end permutation $\mathcal S$ of
[slabs (1)](overlap_cut_slabs_dec19.md) after putting crossing links
to identity. For $U=\widehat Z,\widehat R$ write
$$
 M_U=\tfrac12(U_o+\mathcal S^\dagger U_e\mathcal S),\qquad
 F=M_{\widehat R}M_{\widehat Z}^{-1}
$$
using odd and reflected even direct sums, before permutation.
Then
$$
 \|M_{\widehat Z}^{-1}\|\le1+\sqrt2,\qquad
 p_{\rm circle}/\prod_{X\ {\rm intervals}}\sqrt{p_{XX}}
                           =|\det F|^{1/2}.                         \tag{1}
$$
Indeed thermal circle §1 uses only the end isometries, equal
**boundary** spaces and the whole Wilson gap. In mixed (1) of
[the resolvent calculation](overlap_cut_mixed_dec19.md), the two
Dirichlet matrices may have different sizes since their inverses
are compressed separately to the common end space. The oblique
inverse still has norm at most $1+\sqrt2$. The rotation on the two
spectral copies commutes with $\mathcal S$. Thus boundary sign (1)
and its two frame changes give (1) without a bound on $q$ or any
comparison of interior dimensions. Only the later repeated-diagonal
bound of thermal circle required a bounded $q$.

We use relative determinants throughout. If the denominator $B$
is boundedly invertible and $A-B$ has finite rank, write the ratio
as $\det(AB^{-1})$. Invertible common left and right factors do
not change it, and ratios of products multiply if all denominators
are invertible, by conjugation. In particular for bounded $X,Y$
changing by finite rank between two samples, the ratios for
$1+XY$ and $1+YX$ agree. Eliminate either identity diagonal of
$\left(\begin{smallmatrix}1&X\\-Y&1\end{smallmatrix}\right)$
at each sample. The triangular factors have relative determinant
one, and if one denominator is invertible so is the other by the
same eliminations. This argument also transports uniform inverse
bounds for bounded factors. It requires no determinant for a
single multiplication operator.

## 2. Joining at only one end

Let $X,Y$ point toward a common right end, and let $I$ concatenate
$X$ and the time reversal of $Y$ there. Write $B_X,C_X$ for the
right-end compressions of $\widehat Z_X,\widehat R_X$, and likewise
on $Y$. Put
$$
 Z=\frac1{\sqrt2}\begin{pmatrix}1&B_X\\-B_Y^\dagger&1\end{pmatrix},
 \qquad R=\frac1{\sqrt2}\begin{pmatrix}1&C_X\\-C_Y^\dagger&1\end{pmatrix}.
$$
We claim
$$
 \boxed{\displaystyle
 \|Z^{-1}\|\le C,\qquad
 J(X,Y)=\sqrt{\frac{p_{II}}{p_{XX}p_{YY}}}
                   =|\det(RZ^{-1})|^{1/2}.}                       \tag{2}
$$
On $X=Y$ also $\|R^{-1}\|\le\sqrt2$. The same claims hold at
a common left end with the corresponding compressions.

Use (1) on $X,\mathrm{rev}(Y),Y,\mathrm{rev}(X)$. Reorder even
copies as $X,Y$. The left signs on $X,Y$ are $-,+$, the right
ends are exchanged with two minus signs. Negate the even $X$
copy, which commutes with its unitary. The permutation is now
$$
 S=1+P^\dagger(J_0-1)P,\qquad
 J_0=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
$$
with $P$ extracting the two right ends. For common left ends use
the circle starting at $X$ with the right ends matched to their
own mirrors, and negate both even copies to obtain the same form
up to replacing $J_0$ by $-J_0$. Both signs give the same result.
Write $U$ for the two-copy unitary. The average is
$S^\dagger[(S+USU^\dagger)/2]U$. The relative unitary on the right
has determinant of modulus one. The middle factor is
$$
 A_0+\tfrac12 UP^\dagger(J_0-1)PU^\dagger,\quad
 A_0=(1+S)/2,\qquad A_0^{-1}=1-P^\dagger J_0 P .
$$
Remove $A_0$ and cycle to the inner ends as above. With
$C=PUP^\dagger$ this gives
$$
 1+(J_0-1)(1-C^\dagger J_0 C)/2
          =(1+J_0)(1-J_0 C^\dagger J_0 C)/2.
$$
After the common factor, the two blocks for the physical
unitary are $1+C_Y^\dagger C_X$ and its adjoint. The background
blocks use $B$ instead. The inverse bound of (1) transfers to both
background blocks by bounded elimination. Eliminating the first
diagonal of $Z,R$ gives the first of each of these blocks, with
the common scalar removed. Thus $|\det F|=|\det(R Z^{-1})|^2$
and $p_{II}/(p_{XX}p_{YY})=|\det(R Z^{-1})|$ by (1).
On the diagonal $R^\dagger R$ has both diagonal blocks at least
$1/2$ and zero off-diagonal blocks, as does $R R^\dagger$.
This proves (2).

## 3. The inverse at the join

For the same reflected four intervals let $M=2\Gamma D_{II,v}$.
In the two leg coordinates of the joined reflection write
$\mathcal T$ for the direct sum on the **first leg** of the rows
$T$ of the two physical pieces in forward orientation. Let
$\mathcal W$ be the corresponding direct sum of $W$. With $P$
now the projection onto both interior ends on their full spectral
space, [comparison of ends (4)](overlap_frequency_ends_dec20.md)
and [mass increment (3)](overlap_length_increment_dec22.md) give
$$
 b_I=\mathcal B+\mathcal T L_1\mathcal T^\dagger,\quad
 G=1+L_1P\mathcal W P,\quad
 G^{-1}=1-L_1P\mathcal T^\dagger b_I^{-1}\mathcal T P,\qquad
 L_1=P L_1 P,\quad \|L_1\|\le C.                                    \tag{3}
$$
Here $\mathcal B$ is the direct sum of the two $b$ matrices.
We prove for $s\ge1$
$$
 \boxed{\displaystyle
 \#\{\sigma(G^{-1})>C e^s\}
             \le\#\{\sigma(F)< e^{-s}\}.}                          \tag{4}
$$
The $F$ on the right uses **all four intervals**. Bounds on
$|\det G|$ alone would not give this estimate.

Indeed in the odd and even frames let $\mathcal T_4$ include all
four rows and put $\mathcal B_4=\operatorname{diag}(b_o,-b_e)$.
By [relative graphs (1)](overlap_cut_graphs_dec19.md) we have
$M=\mathcal B_4+\mathcal T_4 E\mathcal T_4^\dagger$ in those frames.
Compress $E$ to the two projection ranges of boundary sign §1
since the rows are supported there, including the permutation in
the even identification. Write $W_4=\mathcal T_4^\dagger
\mathcal B_4^{-1}\mathcal T_4=\operatorname{diag}(W_o,-W_e)$.
Boundary sign (1) factors $E=L R'$ through the odd range, with
$$
 L=\binom{1}{\mathrm i V_-}C_0^{-1},\qquad
 R'=(-\mathrm i V_+\quad 1),\qquad C_0=(V_++V_-)/2 .
$$
The two factors are uniformly bounded. Then
$$
 \begin{aligned}
 K&=1+R'W_4 L
    =[V_+(1-2\mathrm i W_o)+(1-2\mathrm i W_e)V_-](2C_0)^{-1},\\
 \mathcal T_4^\dagger M^{-1}\mathcal T_4
               &=W_4-W_4 L K^{-1} R' W_4 .
 \end{aligned}                                                       \tag{5}
$$
The first line follows in the displayed order. Multiplying the
numerator and denominator on the right by the odd boundary unitary
$Z_o$ of boundary sign §2 and changing frames as in its §3 makes
$K$ unitarily conjugate to $F$. The second line is the inverse
update, with $\|W_4\|\le1$. In particular a rank split for
$F^{-1}$ transfers to this entire sandwich at the same rank.

To see the compression to (3), in joined leg coordinates
$M=\left(\begin{smallmatrix}a_I&F_I\\ F_I&-a_I\end{smallmatrix}\right)$
with $b_I=a_I+\mathrm i F_I$. For
$V_\pm'=\binom1{\pm\mathrm i}/\sqrt2$,
$M V_+'=V_-' b_I$, hence $b_I^{-1}=(V_+')^\dagger M^{-1}V_-'$.
Each $V_\pm'\mathcal T$ is $\mathcal T_4$ times a bounded
map after the fixed lattice identifications. Explicitly, undoing
a reversal by $\Gamma\gamma_4$ sends the internal Wilson matrix
to its negative and interchanges the two end projections with
the spin rotation. The reflected double in those coordinates is
the original double with its two legs exchanged. Its second
resolvent row at spectral variable $t$ is the first row at
$-t$ times the leg rotation, by anticommutation. Thus on a
reversed piece the row differs only by the unitary spin and end
identifications, leg exchange, rotation and spectral reflection.
The extra site signs are constant per piece. Both copies of
each piece are present in $\mathcal T_4$. This proves the claimed
factorization with norm bounded independently of the lengths.
Now (3) and (5) transfer the split, giving (4).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
