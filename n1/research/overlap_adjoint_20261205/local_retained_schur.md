# Chiral index, oriented block elimination and physical-mass compensation

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), C14, independent adjoint-overlap route. Input main `44e3d4238f76eaecacc2a88a260656ce64898617`. Li Botao (human operator), OpenAI Codex agent `/root/phase_review` (derivation).

Use the half overlap $D$, the original charge $C$, chirality $\mathrm{chir}$, and the antiunitary map $v\mapsto\mathrm{spinJ}\,\overline v$ from [the full measure](measure_and_chiral.md). Use the block-diagonal orthogonal projection $P$ and its complement $F=1-P$ from [the enlarged-cell construction](block_local_soft_space_review.md). They commute with chirality and with the antiunitary. The charge identity $P^TC=CP$ follows from $P^*=P$, $P\,\mathrm{spinJ}=\mathrm{spinJ}\overline P$, and $C=\mathrm{spinJ}^{-1}\mathrm{chir}$. No fixed rank or diagonal choice of spin components is needed. On every admitted field the complementary compression of $\operatorname{Re}D$ is bounded below by $ch$, with $c>0$ independent of the cutoff, $h=\beta^{-1/2}$, for the sufficiently fine running lattices of that construction. Write $H=FDF$ on $\operatorname{ran}F$, using its inverse only on this range. Strict accretivity gives $\|H^{-1}\|\le(ch)^{-1}$. All statements on an empty summand use the empty determinant and Pfaffian one.

## Exact chiral operator and physical index

For $x\in\operatorname{ran}P$ let $Tx=x-H^{-1}FDx$, and let $S=PDT$ be the Schur complement on that range. Since $FDT=0$ and $PT$ is the identity there, $DTx=Sx$. With the full overlap identity $\operatorname{Re}D=D^*D$ this gives
$$
 \operatorname{Re}\langle x,Sx\rangle
 =\operatorname{Re}\langle Tx,DTx\rangle
 =\|DTx\|^2=\|Sx\|^2 .
$$
Polarizing the quadratic forms gives $S+S^*=2S^*S$. Thus $2S-1$ is an isometry, hence unitary in finite dimension, and $S$ is a normal contraction. Taking the Schur complement commutes with adjoints and with conjugation by $\mathrm{chir}$, which leaves each summand invariant. In particular, writing $\mathrm{chir}_P$ for the restriction,
$$
 S^*=\mathrm{chir}_P S\mathrm{chir}_P,\qquad
 \mathrm{chir}_P S+S\mathrm{chir}_P=2S\mathrm{chir}_P S .
$$
The restricted antiunitary intertwines all four blocks and their inverses whenever defined, so commutes with $S$ as well.

If $Du=0$, the discarded equation gives $Fu=-H^{-1}FDPu$. Conversely, $Sx=0$ gives $DTx=0$. Consequently $P:\ker D\longrightarrow\ker S$ is an isomorphism, inverse $T$ on this kernel. As $P$ commutes with chirality, it preserves both chiral multiplicities. In the normal spectral decomposition of either operator, chirality takes each nonreal eigenspace at $z$ into the orthogonal eigenspace at $\overline z$. The only real eigenvalues on its circle are zero and one, and the multiplier $1-z$ vanishes at one. This proves, including for an unbalanced retained chirality,
$$
 \operatorname{Tr}_{\operatorname{ran}P}[\mathrm{chir}_P(1-S)]
 =\operatorname{Tr}_{\ker S}\mathrm{chir}_P
 =\operatorname{Tr}_{\ker D}\mathrm{chir}
 =\operatorname{Tr}[\mathrm{chir}(1-D)] .
$$

## Pfaffian signs at arbitrary retained rank

Take any orthonormal basis adapted to $\operatorname{ran}P\oplus\operatorname{ran}F$; let $C_P,C_F$ be the bilinear pullbacks of $C$ to those bases. The mixed charge block vanishes by $P^TC=CP$. Unitarity of the change of basis and of $C$ makes both skew restrictions unitary. The antiunitary squares to minus the identity on each summand, so both dimensions are even. The triangular matrix with identity diagonal and lower left block $-H^{-1}FDP$ has determinant one. Its skew congruence diagonalizes the full charge-weighted form into $C_P S$ and $C_F H$. Dividing the transformed Pfaffian identity by the transformed identity for $C$ cancels the basis determinant:
$$
 \frac{\operatorname{Pf}(CD)}{\operatorname{Pf}(C)}
 =\frac{\operatorname{Pf}(C_FH)}{\operatorname{Pf}(C_F)}
  \frac{\operatorname{Pf}(C_PS)}{\operatorname{Pf}(C_P)} .
$$
Under any further unitary basis change within either summand its numerator and denominator acquire the same determinant. Each displayed ratio on that summand is therefore intrinsic. For $H_t=(1-t)1+tH$, $0\le t\le1$, strict accretivity excludes a zero. Its determinant is real by antiunitary symmetry and positive by continuity from one. Its normalized Pfaffian squares to that determinant and starts at one, so is strictly positive. With $H$ replaced by $S$, the same argument applies for $t<1$ by accretivity, and continuity gives a nonnegative normalized retained Pfaffian at $t=1$. The full original lattice has $\operatorname{Pf}(C)=1$ in the source orientation. Values at exact physical zero modes require no regularization of $D$. The proof applies on each rank stratum. For the Borel projector of the enlarged-cell construction each intrinsic factor is measurable: on a fixed rank stratum apply Gram–Schmidt to the first linearly independent projected coordinate columns in lexicographic order. There are finitely many choices at every cutoff.

The true block source rows annihilate $F$ by the definition of $P$. Under the displayed triangular change the retained coordinate stays fixed. Integrating the discarded Grassmann variables multiplies every such ordered insertion by the same oriented discarded factor when the Berezin measures are normalized by their charge Pfaffians. In particular one does not divide by a possibly vanishing retained vacuum. The original source contacts from physical blocking are carried through as given.

## Off-diagonal bounds in the core-block metric

Let $d_N(x,y)$ be the fine graph distance and $d_{\rm B}(i,j)$ the graph distance between the disjoint core blocks $i,j$ (adjacency across one fine bond, with periodic identification). Write $i(x)$ for the block of $x$. A fine path projects to a block walk, hence $d_{\rm B}(i(x),i(y))\le d_N(x,y)$. The admitted overlap has $\|D(x,y)\|\le A e^{-\mu d_N(x,y)}$ with uniform $A,\mu>0$, by its finite-range sign approximation. For any fixed block $j$ put $w(x)=d_{\rm B}(i(x),j)$. Multiplication by $e^{\theta w}$ commutes with $P,F$. Conjugation changes each fine kernel entry of $D$ in norm by at most
$$
 A\theta d_N(x,y)e^{-\mu d_N(x,y)/2},\qquad 0\le\theta\le\mu/2 .
$$
The row and column sums of the last bound are at most $K\theta$ with, for example, $K=A\sum_{n\ge0\ {\rm distance\ shells}}16\binom{n+3}{3}n e^{-\mu n/2}$. Each torus shell has at most the corresponding number of integer lattice points bounded by $16\binom{n+3}{3}$. The Schur norm test and compression give the same perturbation estimate for $H$. For $\theta=\min(\mu/2,ch/(2K))$, a Neumann inverse bound gives
$$
 \|e^{\theta w}H^{-1}e^{-\theta w}\|\le\frac{2}{ch},\qquad
 \|(H^{-1})_{ij}\|\le\frac{2}{ch}e^{-\theta d_{\rm B}(i,j)} .
$$
Each subscript $ij$ is the map from block $j$ to block $i$. Inserting the weighted factors in $S=PDP-PDFH^{-1}FDP$ and using $\|D\|\le1$ gives
$$
 \|S_{ij}\|\le
 \left[1+K\theta+\frac{2(1+K\theta)^2}{ch}\right]
 e^{-\theta d_{\rm B}(i,j)} .
$$
The decay rate here is expressed per core block and depends on $h$.

## Uniform three-mass cancellation after local elimination

Set $K_0=D^*D$, a positive contraction, and use the positive-mass Pfaffian $p_m$ and compensated product $G_3$ of [the mass calculation](compensated_mass_sharp_constants.md). Since $D+D^*=2K_0$, the full determinant formula in the physical normalization is
$$
 p_m=\det[K_0+m^2(1-K_0)]^{1/4},\qquad m\ge0 .
$$
Compress the positive matrix $K_0+s(1-K_0)$ to $\operatorname{ran}F$, where $s=m^2$. The resulting matrix is $H_s=H_0+s(1-H_0)$ with $H_0=F K_0 F\ge ch$ on this range. Let $S_s$ be its corresponding Schur complement on $\operatorname{ran}P$ in the full positive matrix. For $0\le s\le1$ the block $H_s$ is invertible, and
$$
 p_{\sqrt s}=\det(H_s)^{1/4}\det(S_s)^{1/4}.
$$
At $s=0$ the identity allows a zero on the retained side. $S_0$ here is a Schur complement of the squared operator; $S$ above is the Schur complement of $D$ itself.

Let $x=N^{-2}$ and $3x\le1$. At the same links and with the same projector in all four factors the eliminated contribution to $G_3$ is
$$
 \left[\frac{\det(H_x)^3\det(H_{3x})}{\det(H_{2x})^3}\right]^{1/4}.
$$
For an eigenvalue $u\in[ch,1]$ of $H_0$, put $v=x(1-u)/u$. After division by its zero-mass eigenvalue factor, the fourth power of the corresponding mode factor is $(1+v)^3(1+3v)/(1+2v)^3$. The logarithmic derivative with respect to $v$ is $6v^2/[(1+v)(1+2v)(1+3v)]$, between zero and $6v^2$. Integration from zero and summation counting multiplicities consequently give the all-field bound
$$
 0\le\frac14\log\frac{\det(H_x)^3\det(H_{3x})}
 {\det(H_{2x})^3\det(H_0)}
 \le\frac{\dim\operatorname{ran}F}{2}\left(\frac{x}{ch}\right)^3
 \le\frac{6\beta^{3/2}}{c^3 N^2}.
$$
Thus the exact same-field expression retaining $\det(H_0)^{1/4}$ and the three positive-mass $\det(S_s)^{1/4}$ factors bounds $G_3$ from below, and from above after multiplication by the exponential of the displayed bound. The comparison remains valid under integration against the original positive gauge weight. Control of the integral of those retained factors relative to the actual vacuum $Z_0$ is still required by C14.

[The exact algebraic replay](check_local_retained_schur.py) checks six singular or nonsingular fixtures with complex, spin-mixing retained projectors of ranks two, four and six, the two index traces, all 84 even source coefficients in these cases, and the scalar compensation derivative. The fixtures test finite algebra. The gauge-field and block-distance estimates follow from the hypotheses and proofs above.
