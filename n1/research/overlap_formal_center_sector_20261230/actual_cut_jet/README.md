# Seven cut deformations and strict positivity for all even labels

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655) · [Reproduction and provenance](RUN.md) · [Source pins](pins.json) · [Lean and symbolic log](replay.txt)

**Finite result.** For equal positive even sides, every externally specified even center-flux label, every labelled representative of it, every real gauge coupling parameter $\beta$, every site order and every real mass $m\ge0$, the actual one-Majorana partition integral in these conventions has imaginary part zero and strictly positive real part. [`even_massless` and `even_nonnegative_mass`](CutPositive.lean) are direct Lean 4.32 theorems. The new case is the seven nonzero cuts at $m=0$. This completes the qualitative finite positivity question from the prior `actual_even_witnesses` packet, including the massless normalization relevant to [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907).

All statements live in `Actual1655.EvenFlux`. The argument uses the frozen original YM modules and the signed Pauli lattice built on them. Its shortest entry points are `import CutPositive` and `import DetJet` on the path in [RUN.md](RUN.md).

| Declaration | Result |
|---|---|
| [`cut_jet`, `cut_entry_limit`](CutJet.lean) | The full right reduced block divided by $t^2$ tends to $K$ from either side. Every matrix entry has the corresponding limit. |
| [`cut_entry_nonzero`](CutEntry.lean), [`cut_entry_near`, `cut_det_near`](CutJet.lean) | $K_{0,2}\ne0$ in the actual gamma convention. For all sufficiently small $t\ne0$, both the entry and determinant of the unscaled block are nonzero. |
| [`cut_open`, `cut_witnesses`](CutPositive.lean) | Positive density, a nontrivial corrected plaquette and nullity zero along the punctured path, transferred to the given background by one fixed link cochain. |
| [`cut_det_jet`, `cut_pf_jet`](DetJet.lean) | Exact leading asymptotics of the full massless determinant and the oriented vacuum Pfaffian along that path. |
| [`cut_massless`](CutPositive.lean) | The integrated massless partition is real and strictly positive on each exceptional class. |
| [`even_massless`, `even_nonnegative_mass`](CutPositive.lean) | The above integrated result for all 36 even external labels, extended to all real nonnegative masses. |

The operator and witness statements require only $N\ge2$. Pfaffian signs and integrated conclusions require $N=2n$ and positivity of the side. Quantification is per fixed $N$. There is no uniform radius in these theorems.

## Definitions and evidence chain

* `Labelled b l` requires a Boolean face table $b$ symmetric under interchange, false on the diagonal, cube-closed, with six periods on one transverse slice equal to $l$. `every_slice` and `to_sheet` in the prior `ExternalEven.lean` prove slice independence and the exact change to the double-wrap sheet. The bit order is $01,02,03,12,13,23$. Even means $l_{01}l_{23}+l_{02}l_{13}+l_{03}l_{12}=0$ modulo two. This condition concerns the background, without an index or spectral parity hypothesis.
* Nonzero cuts have $l_{ij}=1_{i\in L}\mathbin{\mathrm{xor}}1_{j\in L}$ for a nontrivial bipartition of the four axes. Fix the choice of $L$ and the two distinct axes $a,b$ in its complement from `cutData` (file `CutLabels.lean`). Thus $\ell=|L|$ is one or two. The other 28 even nonzero labels use `regular_massless`. The all-zero sheet uses `untwisted_massless`. The prior `SeamChoice.lean` verifies the counts.
* Use the [first-wave deformation, sections 1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6368cc44e605f9aba49d433187a4075580a5194e/n1/research/overlap_formal_center_sector_20261230/flat/deformation.md) with the exact lifts of `QSeam.lean` and `CutPath.lean`. The outgoing wraps are $+i\sigma_1$ on $L$ and $+i\sigma_2$ on its complement. The earlier note's negative choices differ by center signs on complete wraps, which preserve the corrected face table and adjoint action. All four original negative spin seams stay in the Wilson shifts. For $\theta=\pi/N$ and $\phi(x)=\theta\sum_{i\in L}x_i$, multiply each link **on the left** by $\exp(-i\sigma_2 t f_\mu(x)/2)$, with $f_a=\cos\phi$, $f_b=\sin\phi$ and the other two profiles zero. The mass-one Wilson kernel and half-overlap use all three adjoint colors and four spin components.
* The corrected fundamental cap $1/120$ supplies the represented cap $1/60$ on the support. The inherited partition integrates the density times one ordered Pfaffian with respect to probability link Haar. Site reindexing and the physical orientation at mass one are inherited exactly. No division by the vacuum weight enters the witness or transfer.

## Proof of the limit

Write $A(t)$ for the Wilson `H0`, $H=\Gamma A$, $U=\Gamma\,\mathrm{polarity}(H)$, $D=(1+U)/2$ and $P=U^\dagger A$. On the safe band, [Polar.lean](Polar.lean) proves $P$ is positive, invertible, $P^2=A^\dagger A$ and $A^\dagger D=(A^\dagger+P)/2$. The path is safe near zero by continuity and positive corrected density. $P,D$ are continuous there at zero. The proof differentiates only the action of $A,A^\dagger$ on the fixed spin columns.

Let $X$ be the four constant color-$z$ spin columns with site factor $N^{-2}$, so $X^\dagger X=1$. The earlier cut-frame theorem gives exactly four flat zero modes, $DX=0$ at zero and an invertible $D(0)+XX^\dagger$. In a neighborhood of zero define
$$
 v=(D+XX^\dagger)^{-1}X,\qquad R=1-X^\dagger v,\qquad C=X^\dagger A v.
$$
This is the prior `reduced`, with the unit-strength additive shift. In particular $v(0)=X$ and $Dv=XR$. All inverse uses are justified by invertibility in that neighborhood.

**First variation.** [JetPath.lean](JetPath.lean) computes the signed forward and backward hops with the backward link evaluated at $x-\hat\mu$. It proves
$$
 F=(A+1)X/t\to Y,\qquad B=(A^\dagger+1)X/t\to -Y,
 \qquad X^\dagger(A-A^\dagger)X=0
$$
where $Y$ has only color $x$, equal there to $N^{-2}(\cos\phi\,\gamma_a+\sin\phi\,\gamma_b)$. The reversal identity here applies to columns on $X$. Set
$$
 G=\sin\theta\sum_{i\in L}\gamma_i,\quad J=G\gamma_a\gamma_b,\quad
 w=-1+\ell(1-\cos\theta),\quad r=\sqrt{w^2+\ell\sin^2\theta},\quad
 c=\frac1{(1+r)(r+w)} .
$$
In particular $r>|w|$. [JetModes.lean](JetModes.lean) proves the flat actions on $Y,Z$ including seam continuation, and [JetGram.lean](JetGram.lean) contracts the columns. The identities include $Z=-YJ$, $Y^\dagger Y=1$, $X^\dagger Z=0$, $A_0Y=wY+Z$, and $A_0Z=wZ-(r^2-w^2)Y$. The polar root acts by $r$ on these columns. The two displayed wave matrices need not span independent planes.

**Shifted solve.** [Energy.lean](Energy.lean) and [JetSolve.lean](JetSolve.lean) use the exact left multiplier $M=2(P+1)A^\dagger$. Its order matters.
$$
 MD=P(1+A^\dagger)+A^\dagger(1+A)=(P+1)(A^\dagger+P).
$$
For $u=(v-X)/t$, the shifted equation now reads
$$
 M(D+XX^\dagger)u=-(PB+A^\dagger F).
$$
The limiting left matrix is invertible. [JetVelocity.lean](JetVelocity.lean) checks directly that $V=cZ$ solves the limiting equation with $X^\dagger V=0$. Hence $u\to V$ by continuity of matrix inversion. This argument avoids any differentiation of the polar root.

**Quadratic term.** [JetBlock.lean](JetBlock.lean) gives two exact identities
$$
 R+R^\dagger=4R^\dagger R,\qquad
 E=v^\dagger(A-A^\dagger)v=2(R^\dagger C-C^\dagger R).
$$
The factor four follows by compressing $D+D^\dagger=2D^\dagger D$ and using $Dv=XR$ and $X^\dagger v=1-R$. For the second equation use $A-A^\dagger=2(D^\dagger A-A^\dagger D)$. Expanding $v=X+tu$ and applying the vanishing skew compression gives
$$
 E/t^2=u^\dagger\big((A-A^\dagger)u+F-B\big)-(F-B)^\dagger u
 \longrightarrow \big(4c-2(r^2-w^2)c^2\big)J=4K,\qquad
 K=\frac{1+2/(r+w)}{2(1+r)^2}J.
$$
The last equality is the ordinary coefficient of $t^2$ for the reduced block. Put $T=R/t=-X^\dagger u$ and $W=(C+1-R)/t=B^\dagger v$. Then $T\to0$ and $W$ converges. The identity in [Balance.lean](Balance.lean) reads
$$
 R/t^2=\tfrac14\big(E/t^2-2(T^\dagger W-W^\dagger T)+8T^\dagger T\big).
$$
[LimitBalance.lean](LimitBalance.lean) and [CutJet.lean](CutJet.lean) give $R/t^2\to K$. Since $K^\dagger K$ is a strictly positive scalar times the identity by `cutS2_gram` and `cutLambda_pos`, the reduced determinant stays nonzero locally off zero. [CutEntry.lean](CutEntry.lean) also verifies $(\sum_{i\in L}\gamma_i)\gamma_a\gamma_b$ at $(0,2)$ explicitly for every cut choice. The proof of the limit uses the full lattice columns.

**Determinant and orientation.** The inherited determinant reduction is
$\det D=\det(D+XX^\dagger)\det R$. Consequently
$$
 \frac{\det D(t)}{t^8}\to d=\det(D(0)+XX^\dagger)\det K\ne0.
$$
For positive even sides, the square of the massless oriented vacuum Pfaffian equals $\det D$. [DetJet.lean](DetJet.lean) uses `vacuum_interval`, proved by spectral pairing with the physical mass-one orientation, on the supported path. [CutRoot.lean](CutRoot.lean) therefore selects
$$
 \frac{\mathrm{vacuum}(e,Q(t),0)}{t^4}\to\sqrt{|d|}>0.
$$
Here $t$ changes the **links**. The earlier quadratic mass coefficient at the flat point concerns a different variable. Neither statement evaluates a gauge integral by interchanging a limit.

**From a path to Haar positivity.** The corrected density is positive for all sufficiently small $t$, and the prior `cutPath_nonflat` gives a nontrivial corrected face for sufficiently small nonzero $t$. The determinant identity yields nullity zero there. `cut_witnesses` uses the same cochain for all $t$, with `change_corrected`, `change_density`, `change_support` and `change_kernel`. Separately, `cut_massless` applies `cut_positive_of_limit` to the full matrix limit. That criterion uses the earlier local 0-or-4 nullity result to turn nonvanishing of the reduced block into a supported zero-nullity configuration. The spectral `massless_iff` uses nonnegativity, continuity on the support and full support of probability link Haar to obtain strict positivity. No positive Haar mass is assigned to the curve itself.

The inherited transport compares only representatives differing by an exact cochain. Fixed-row insertions retain their order and spectators must be pulled back as in `ChangeFaces.lean`. Center blindness of the adjoint supplies no equality between distinct fluxes. There is no replacement of the single Pfaffian by a determinant in the integral.

## Limits and next use

This closes the exceptional finite positivity premise of the earlier `LiftTest.lean`. The owner can use `even_massless` directly as the finite denominator sign input. To obtain a uniform quantitative estimate one still needs an explicit controlled neighborhood and a lower bound on its weighted mass across the requested scales. The non-effective punctured neighborhoods here do not certify the earlier note's specific $t_*$ or gap. Odd labels, a sector-wide flux-to-index congruence, source-dependent contact terms, normalized correlation estimates, continuum and volume limits and supersymmetry restoration are outside these results.
