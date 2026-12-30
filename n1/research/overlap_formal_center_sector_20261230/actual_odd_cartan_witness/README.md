# A corrected SU(2) Cartan witness for all 28 odd labels

[Replay and review](RUN.md) · [Input pins](pins.json) · [Compiler output](replay.txt) · [Joint import](OddCartan.lean) · [Exact checks](check.py)

This is a finite supplier for [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), route `adjoint_overlap`, D11/A09. It implements the reference of [F, anchors section 2](../../overlap_d11_nonexact_center_flux_20261226/anchors.md#L109) against the frozen assembled YM graph. The Lean namespace `Actual1655.EvenFlux` comes from the earlier cohomology client. Its `Labelled` predicate covers every parity.

**Proved without a flux-to-index hypothesis.** For each of the 28 rank-four binary flux labels, every representative and every real holonomy offset, the explicit Cartan links lie in the strict positive gauge region at every even $N\ge20$. This cutoff is sharp among even sides for these links. The Haar integral of the gauge density is positive. The actual massless adjoint kernel has dimension exactly twice the kernel dimension $r$ of one specified charged spinor line. The oriented single Majorana vacuum has order $r$ at zero mass. Two strict tests using finite polynomials in a Wilson kernel are together equivalent to full nullity two.

**Still conditional.** No successful evaluation of those tests on a physical odd lattice is claimed. The finite result leaves $r$ open. A second proof reduces an eventual upper bound to precompactness, consistency on Wilson test vectors and a limit-space dimension bound. For a leading integrated linear coefficient, the finite client also needs a support-wide lower bound, or the stronger external trace law. Binary flux parity supplies none of these spectral inputs here.

## Links and corrected support

The sites are $(\mathbb Z/N)^4$, with representatives $0,\dots,N-1$. An external $b$ is symmetric with zero diagonal, cube closed, and has six specified periods on one transverse slice. The previous `to_sheet` finds a sign cochain $z$ with `changeFaces b z = sheets (form l)`. All slices have those periods. The label order is $01,02,03,12,13,23$.

[MagneticLift](MagneticLift.lean) uses the original `CenterFlux.integralLift`. For bits $(a,b',c,d,e,f)$ put $u=af$, $v=b'e$. The strict upper triangle $U$ has entries
$$
 (a,\ (2u-1)b',\ (1-2(u\oplus v))c,\ d,e,f).
$$
Then $M=U-U^t$ has entries of absolute value at most one, with the required parity and integer Pfaffian $h=af\oplus b'e\oplus cd$. `odd_label_count` counts exactly 28 labels with $h=1$ by kernel reduction. For these labels the integer determinant is one, as also checked for all lifts by [check.py](check.py). The integer Pfaffian here refers to the four-by-four flux matrix, distinct from the field Pfaffian.

With $w_j(x)=1_{x_j=N-1}$, $\lambda=\pi/N^2$ and real $\alpha_j$, the **fundamental half-angle** and periodic links are
$$
 s_j(x)=\lambda\sum_k (U_{kj}-Nw_j(x)U_{jk}) x_k+\frac{\alpha_j}{2N},
 \qquad Q_j(x)=Z(s_j(x)),\quad Z(s)=\mathrm{diag}(e^{-is},e^{is}).
$$
[CartanPhase](CartanPhase.lean) proves the forward curl $(\lambda-\pi w_iw_j)M_{ij}$ by accounting for each coordinate increment $1-Nw_i$. [CartanFaces](CartanFaces.lean) removes exactly the double-wrap sign using $Z(\pi)=-1$. The corrected face on the sheet and on the recentered field $Q^z$ for $b$ is $Z(\lambda M_{ij})$, with fundamental operator chord at most $\lambda$. There are exactly $4N^3$ outgoing wrap bonds. [CartanBonds](CartanBonds.lean) bounds the other **sheet** links by $3\pi/N+|\alpha_j|/(2N)$ in chord. Arbitrary sign recentering need not preserve this last link bound.

[ZRot](ZRot.lean) and [CartanThreshold](CartanThreshold.lean) prove the strict gauge witness by choosing a midpoint of angle $\lambda M_{ij}/2$. Both chords are strictly below $1/240$ for $N\ge20$. On every odd label a unit entry occurs, and at even $N\le18$ the necessary corrected chord bound fails since $2\sin(\pi/(2N^2))>1/120$. The proof includes elementary bounds $3\le\pi<10/3$. This exclusion concerns this ansatz only.

[CartanTransport](CartanTransport.lean) gives `magnetic_threshold`, `recentered_support`, `cartan_anchor` and `labelled_gauge_positive`. For real $\beta$ the strict density implies a positive gauge integral against product probability Haar. The represented cap $1/60$ follows on closed support. `magnetic_safe` supplies the safe band for physical and Pauli frames and all three scalar frames. Conversely [FundamentalObstruction](FundamentalObstruction.lean) proves that for **every nonzero label**, every field on its closed support, and every link sign choice, some uncorrected fundamental plaquette has chord at least $2-1/120$. Indeed some changed face bit remains active by period invariance. Apply the triangle inequality to the two opposite lifts there. This excludes a direct transfer by signs to a uniformly small fundamental cap on the same lattice. It leaves other constructions on covers or other domains open.

## Spin, charge and magnetic translations

The physical Wilson kernel is at negative mass one. We use $G=\Gamma$, $A=H_0$, $H=GA$, $D=(1+G\,\mathrm{sign}(H))/2$ in the original normalization. The four negative spin seams are outside $Q$. [CartanColor](CartanColor.lean) gives the unitary Pauli columns $(x+iy)/\sqrt2,(x-iy)/\sqrt2,z$. Their phases on $Z(s)$ are $e^{iqs}$ for $q=-2,+2,0$. The bilinear Gram matrix interchanges the charged lines and fixes the neutral one. The color determinant is $-i$ and the four-spin field determinant is one. `cartan_charge` tracks the full congruence.

[ColorLine](ColorLine.lean) uses the original `frame`, `anticut N`, and one-dimensional link representation. [MagneticShift](MagneticShift.lean) proves for its actual signed shifts
$$
 T_iT_j=e^{iq\lambda M_{ij}}T_jT_i,\qquad
 \|T_iT_j-T_jT_i\|=|e^{iq\lambda M_{ij}}-1|\le2\pi/N^2.
$$
[MagneticCycle](MagneticCycle.lean) evaluates the signed scalar product along each coordinate circle through a fixed transverse position as
$$
 -\exp\!\left(iq\left(\alpha_j/2+(\pi/N)\sum_k M_{kj}x_k\right)\right).
$$
One spin minus survives per circle. The neutral line stays antiperiodic on all four axes. This is a scalar product over bonds, with no extra matrix-power claim.

[CartanSplit](CartanSplit.lean) intertwines shifts, spin, the Hermitian kernel and the safe half-overlap in both directions. [OrthogonalLines](OrthogonalLines.lean) and [CartanNullity](CartanNullity.lean) give a kernel decomposition and exclude a neutral zero by the original free result. [ChargedPair](ChargedPair.lean) derives transpose duality $D_-^t C=C D_+$, equal characteristic polynomials and equal shifted nullities. [CartanTrace](CartanTrace.lean) and [ChargedIndex](ChargedIndex.lean) use the positive Gram matrix of the two zero and grading equations. They give equal charged multiplicities **per chirality**. For $r_\pm=\dim(\ker D_-\cap\ker(G\mp1))$ put $r=r_++r_-$ and $a=r_+-r_-$. Then
$$
 \dim\ker D_{\rm adj}=2r,\qquad \mathrm{Tr}\,G(1-D_{\rm adj})=2a .
$$
`charged_minimal` characterizes full nullity two by unit signed charged index with the opposite chirality absent. A unit index alone permits extra pairs.

[HolonomyIndex](HolonomyIndex.lean) proves constancy of the integer chiral difference along any continuous family over a preconnected parameter space with represented cap. In particular $a$ is independent of $\alpha$ at fixed $N\ge20$ and fixed label. Neither constancy of $r$ nor equality of weights or observables across holonomies follows. An odd $a$ at one offset and $r\le2$ at another suffice for minimality at the latter.

## Finite tests for exact nullity two

[OneTest](OneTest.lean) proves $\dim\ker D_-\le1$ iff $D_-+E_{ii}$ is invertible for some spin-site coordinate $i$, with $E_{ii}$ the unit coordinate projector. By the half-overlap circle equation the perturbed kernel consists precisely of zero vectors of the original operator whose $i$-component vanishes. This test includes the possibility $r=0$.

[FiniteTest](FiniteTest.lean) replaces the exact overlap in verification by a finite matrix polynomial. On a single charged line write $d=4N^4$, $P_k=$ `approxP H k` from the original `Series.lean`, and set
$$
 D_k=(1-G)/2+G P_k,\qquad \epsilon_k=256(511/512)^k.
$$
Since $G$ is unitary and $\|H\|\le16$, `projector_tail` gives $\|D-D_k\|\le\epsilon_k$. Use the following two strict tests for supplied entries.

| Test | Condition | Consequence |
|---|---|---|
| `IndexTest` at offset $\delta$ | $d\epsilon_k+\lvert\mathrm{Tr}\,G(1-D_k)-(1+2p)\rvert<1$ for $p\in\mathbb Z$ | The integer $a$ equals $1+2p$. |
| `PinTest` at offset $\alpha$ | $\|1-Q'(D_k+E_{ii})\|+\|Q'\|\epsilon_k<1$ | A Neumann bound certifies $D+E_{ii}$ invertible. |

Here $Q'$ is a trial matrix on the single charged line. Both tests together imply $r=1$ at $\alpha$, even when $\delta\ne\alpha$. [TestComplete](TestComplete.lean) proves `certificate_iff` for arbitrary fixed $\delta$. If $r=1$, then $a$ is odd, and an appropriate coordinate exists. Taking $Q'=(D+E_{ii})^{-1}$ for the exact operator makes both tests pass eventually at a common $k$. This is existential completeness over complex matrices. It supplies no effective inverse, rounding protocol or physical example. At $N=20$ already $d=640000$ and $d\epsilon_k<1$ first holds at $k=9675$ by exact integer comparison. This checks only a necessary tail inequality.

## A smooth comparison with explicit inputs

The path from [smooth singular values](../../overlap_adjoint_20261205/smooth_thermal_singular_values.md) to an **upper** multiplicity bound can use a single charged line. [WilsonResidual](WilsonResidual.lean) proves the finite operator inequality
$$
 (\mathrm{sign}(H)-H)^*(\mathrm{sign}(H)-H)\le(H^2-1)^*(H^2-1)
$$
by spectral calculus. In each real slot the difference is $|x|(|x|+2)(|x|-1)^2$. The identity $2D^\dagger-(1+A^\dagger)=(\mathrm{sign}(H)-H)G$ therefore gives
$$
 \|(2D^\dagger-(1+A^\dagger))f\|_2\le\|(H^2-1)Gf\|_2 .
$$
The grading is on the right, and the factor two is essential. [WilsonLimit](WilsonLimit.lean) uses genuine counting-pairing isometries $J_N$ into a common complex inner product space, with the following inputs for fixed label and fixed offset.

1. `PrecompactZero` requires strong subsequential compactness of reconstructed normalized exact zeros as even $N\to\infty$.
2. `WilsonTests` requires a fixed subspace $T$ of limiting tests. For each $w\in T$ along each such sequence there must be lattice tests $f_N$ with $J_N(1+A^\dagger)f_N\to w$ and $J_N(H^2-1)G f_N\to0$. The factor $N$ can be absorbed into the sampled test. In the F convention the expected first limit is the negative covariant Dirac derivative.
3. $T^\perp$ must be finite dimensional with a supplied dimension bound.

For an exact normalized zero sequence, $J_N 2D^\dagger f_N$ pairs to zero with the reconstructed sequence. It converges to $w$ by the proved estimate. Thus every strong limit annihilates $T$. [ChargedCompact](ChargedCompact.lean) proves $r\le\dim T^\perp$ eventually. Otherwise in each oversized kernel choose a normalized vector annihilated by projection into $T^\perp$. A strong subsequential limit lies in $T^\perp$, has norm one, and projects to zero, a contradiction. If one already has the stronger `ZeroCompact` with limits in a specified space $K$, `charged_upper` needs only injective linear reconstructions and the finite dimension of $K$.

This proves a typed comparison. No continuum bundle, reconstruction, compactness, test consistency or continuum dimension bound is supplied. In particular, [A09](../../overlap_adjoint_20261205/nonabelian_center_index.md) is motivation for the missing bridge, without being imported as a theorem.

## Ordered sources and integrated implications

[OddCoefficient](OddCoefficient.lean) applies the actual oriented spectral-mass client at $N=2n\ge20$, with arbitrary site ordering and any link sign recentering. The undivided vacuum has every coefficient below $r$ zero and strictly positive real leading coefficient at $r$. Its linear coefficient has positive real part iff $r=1$. For $r=0$ parity rules out a linear term. There is one Majorana Pfaffian with mass variable in $m+(1-m)D$. No sea mass has been introduced.

`cartan_source_pullback` transports the actual ordered fixed-row saturation and mass tests with the size constraint $12N^4=2d+\#\mathrm{rows}$ and either insertion side. The spectator $f$ continuous on the original closed support becomes $f\circ\mathrm{flipLinks}_z$ on the sheet. The equality concerns the corresponding Haar integrals within one cohomology class. It makes no claim about changing a non-equivalent external flux, dividing by a vacuum or positivity of arbitrary insertions.

| Typed client | External hypotheses beyond the stated geometry | Result |
|---|---|---|
| [`above_floor`](OddGateway.lean), [`certified_gateway`](OddCartan.lean) | Full nullity $\ge2$ on the entire closed support, plus $r\le1$ or one successful pin test | Full nullity two at the witness, $Z(0)=0$ and real $[m]Z>0$ by `leading_iff`. The first client states the integrated part. |
| [`odd_minimal_anchor`](OddGateway.lean) | `OddTraceLaw` on the sheet and $r\le2$ | A recentered strict witness with full nullity two and the same integrated conclusions. |
| [`odd_wilson_client`](WilsonLimit.lean) | The three smooth inputs above with $\dim T^\perp\le2$, plus `OddTraceLaw` at the size in question | The same conclusions eventually at fixed label and offset. |
| [`no_first_coefficient`](OddGateway.lean) | `OddTraceLaw` | Zero real linear coefficient iff every supported full nullity is at least six. |

[OddFloor](OddFloor.lean) defines `OddTraceLaw` as $\mathrm{Tr}\,G(1-D)=2+4k(U)$ for **every** field on the closed gauge support of the sheet, where $k(U)$ is integral. The previous chiral pairing then gives full nullity $2(1+2j)$ there and on every cohomologous representative. This is why the charged upper bound two suffices. The law remains external even for an odd label.

## Remaining work

For a physical finite certificate one must still exhibit a successful pin test and either a support floor or a suitable signed-index input for pointwise minimality. A leading integrated linear coefficient needs the floor as well as a minimal witness in these clients. The smooth route leaves the listed analytic inputs and the sector residue unproved. No quantitative onset for minimality, near-zero singular-value gap, low-mode counting estimate, continuum or volume result, or scientific grade follows here. The immediate target for the finite route is one rigorous charged-line inverse residual bound on the exact magnetic links.
