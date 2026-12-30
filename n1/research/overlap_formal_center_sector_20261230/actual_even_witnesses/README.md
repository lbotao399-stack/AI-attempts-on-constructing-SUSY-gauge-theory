# Actual even-flux witnesses for the SU(2) adjoint overlap

**At every positive even side, the source-free massless partition function is real and strictly positive in each of the 28 nonzero even noncut classes.** Lean proves this for every closed binary face representative, every site ordering and every real $\beta$ (in particular $\beta\ge 0$). The proof uses the original four antiperiodic fermion seams, the actual Pauli adjoint action, one positively oriented Majorana Pfaffian, and the corrected fundamental Haar weight. It requires no flux-to-index theorem.

Import `LiftTest` and open `Actual1655.EvenFlux`. See [replay, pins and review](RUN.md) and the [actual declarations](ExternalEven.lean). This is a bounded [Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655) supplier for `adjoint_overlap` and D11/A09. It formalizes a finite part of [the D11 anchor argument](../../overlap_d11_nonexact_center_flux_20261226/independent_volume/anchors.md) and the [flat supplier](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6368cc44e605f9aba49d433187a4075580a5194e/n1/research/overlap_formal_center_sector_20261230/flat). Earlier work already identified the classes. The new result connects them to the actual imported YM overlap, support and partition in Lean.

| Input class | Actual Lean result |
|---|---|
| 28 nonzero even noncuts | `regular_witness` constructs a positive-density field with every corrected face equal to one and full nullity zero. `regular_massless` proves $Z_b(0)>0$. |
| Seven nonzero even cuts | `exceptional_witness` gives a flat field with exactly four complex zeros. `exceptional_quadratic` proves $[m^2] Z_b>0$. It leaves $Z_b(0)$ open. |
| All even classes | `positive_mass` proves $Z_b(m)$ is real and strictly positive for every real $m>0$. |
| Untwisted massless | `Actual1655.Spectral.untwisted_massless` belongs to the preceding packet. |
| Odd labels | Outside this result. No parity or nullity input for those labels is used. |

## Periods and representatives

Take $N=2n>0$, equal on all four axes. A `Label` is six bits $(a,b,c,d,e,f)$ in plane order 12,13,14,23,24,34 (indices 01,02,03,12,13,23 in Lean). Its alternating matrix is `form l`. The binary Pfaffian $af+be+cd$ is `fluxParity`. A cut has $d=a+b$, $e=a+c$, $f=b+c$ modulo two, equivalently $b_{ij}=u_i+u_j$. The zero array is a cut. `regular` means even and noncut, while `exceptional` means even, nonzero and cut. [SeamChoice.lean](SeamChoice.lean) proves the counts by kernel reduction and computes the two seam rows at a nonzero pivot. The seven exceptions are `001011`, `010101`, `011110`, `100110`, `101101`, `110011` and `111000`. On a nonzero decomposable form $A\wedge B$, a cut is exactly the case $(1,1,1,1)\in\operatorname{span}(A,B)$. In the forward direction a nonzero cut is $1\wedge u$ and its row space contains $1$. In the reverse direction choose $1$ as the first basis vector.

`Labelled b l` requires symmetry, false diagonal, binary cube closure, and the six coordinate-plane sums modulo two at one transverse position. [SheetPeriods.lean](SheetPeriods.lean) computes these sums on outgoing double wraps. [TorusBridge.lean](TorusBridge.lean) imports the exact first-wave `Torus.explicitPrimitive`, identifies its `Fin (n+1)` shifts with the actual `Per N` steps, and produces link signs reducing any closed table to such sheets. [PeriodChange.lean](PeriodChange.lean) proves translation cancellation in the plane sums. Thus `to_sheet` needs neither a chosen primitive nor a hypothesis on every slice. `every_slice` and `unique_label` give both independence of slice and uniqueness.

For a binary link table $z$, [ChangeFaces.lean](ChangeFaces.lean) proves the pullback under $U_e\mapsto(-1)^{z_e}U_e$ simultaneously with $b\mapsto b+dz$. This includes backward edges, signed paths, exact corrected plaquettes, probability Haar measure, the original overlap and all kernel dimensions on the safe set. `change_partition` and `change_polynomial` preserve the source-free integral and polynomial. `change_ordered` and `change_tests` handle ordered fixed rows and the undivided saturation and mass tests, pulling a continuous spectator $f$ back to $f((-1)^z U)$. Changing a lift alone need not preserve the fundamental gauge law at fixed $b$. The six flux periods are distinct from the four flat link holonomies. No equality between inequivalent flux labels follows.

## Why the flat field works

For $s_i(x)=1_{x_i=N-1}$ the sheet table is $s_i(x)s_j(x)(A_iB_j+B_iA_j)$. The only nonidentity links are on outgoing wraps, where [QSeam.lean](QSeam.lean) uses

$$
 Q_i=(i\sigma_y)^{A_i}(i\sigma_x)^{B_i}.
$$

The commutator gives the central sign exactly. The three real adjoint axes have negative-sign bits $A_i,B_i,A_i+B_i$. In the fermion shift these multiply the original negative spin wrap. Hence `effective` returns true for an AP direction precisely when the corresponding color bit is zero. [EvenAnchor.lean](EvenAnchor.lean) proves this at the original matrix-entry level. For each regular label every color retains at least one AP direction.

[MixedFourier.lean](MixedFourier.lean) multiplies each normalized original Fourier row by the conjugate AP zero-label wave restricted to the periodic axes. The row phase has norm one, so the columns remain complete. The resulting periodic phase is the original phase divided by that zero-label phase, with a principal argument in $(-\pi,\pi]$. Every retained AP axis excludes zero momentum. [WaveSlots.lean](WaveSlots.lean) embeds each four-spin column into the full site, spin, color order. [Intertwine.lean](Intertwine.lean) pushes the rectangular map through the actual convergent sign series using `Safe.good`. It handles the adjoint reading of $H$ and $\Gamma$ separately. The overlap itself need not be Hermitian. The original `BZ.inverseMode` and the prior `full_left_inverse` then give injectivity of each nonzero symbol. [ColorKernel.lean](ColorKernel.lean) uses completeness to eliminate the whole kernel.

For $D=(1+\Gamma\,\mathrm{polarity}(H))/2$ and $D_m=mI+(1-m)D$, the source-free integral here is
$$
 Z_b(m)=\int \operatorname{Pf}(CD_m(U))
     \prod_{x,i<j}W_\beta((-1)^{b_{ij}(x)}U_{x,ij})\,dU .
$$
The gauge measure uses probability Haar on all independent positive bonds. The bump radius is $1/240$ and the Wilson exponent is $\beta\,\mathrm{ReTr}/2$ in the fundamental representation. The previous support theorem gives the $1/60$ represented cap on closed support from the $1/120$ fundamental cap. The Pfaffian uses increasing coordinates, one replica, and $p_U(1)=+1$ on even sides. The prior `massless_iff` is `leading_iff` at $k=0$. It converts any supported zero-nullity witness into strict positivity of the integral by continuity and positive Haar mass of neighborhoods. All claims concern this unnormalized finite integral.

## Seven cuts and the exact remaining test

For the explicit cut lifts, [Resonance.lean](Resonance.lean) proves that the only kernel is the uniform periodic color's four-spin column $X$. It proves $X^\dagger X=1$, $DX=X^\dagger D=0$, and a linear equivalence with the four spin components. At this field the ordinary mass polynomial starts at $m^2$. Its positive leading coefficient and coefficientwise nonnegativity everywhere on support imply a positive integrated quadratic coefficient. This argument imposes no global nullity floor.

[CutLabels.lean](CutLabels.lean) gives a block $L$ of one or two axes and two distinct transverse axes $a,b$ outside $L$. The wraps are $i\sigma_x$ on $L$ and $i\sigma_y$ on the complement. Their signs differ from the negative lifts of [deformation.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6368cc44e605f9aba49d433187a4075580a5194e/n1/research/overlap_formal_center_sector_20261230/flat/deformation.md) by central wrap signs. The adjoint and corrected plaquettes are unchanged. With $\phi(x)=\pi\sum_{i\in L} x_i/N$, [CutPath.lean](CutPath.lean) left multiplies the two transverse link families by $\exp(-i\sigma_y t f_\mu(x)/2)$, where $f_a=\cos\phi$ and $f_b=\sin\phi$. Lean proves eventual positive density and exhibits a nonidentity corrected face for $0<|t|<\pi$.

Write $D(t)$ for this actual Pauli half-overlap. [Reduction.lean](Reduction.lean) and [SmallRank.lean](SmallRank.lean) use
$$
 A(t)=D(t)+XX^\dagger,\qquad R(t)=1-X^\dagger A(t)^{-1}X .
$$
Near zero $A(t)$ is invertible, $\det D(t)=\det A(t)\det R(t)$ and the kernels of $D(t)$ and $R(t)$ are linearly equivalent. [ParityNear.lean](ParityNear.lean) uses continuity of $p_U(-1)=(-1)^{\dim\ker D/2}$ and of the positive quadratic coefficient to prove local nullity zero or four. This is a neighborhood result only. No identification of the finite trace with an external class is used.

Consequently [LiftTest.lean](LiftTest.lean) proves that **any one nonzero entry of $R(t)$ excludes the entire kernel** sufficiently near zero. `cut_positive_of_entry` requires such an entry at arbitrarily small nonzero $t$. `cut_positive_of_scalar` only needs a nonzero limit of $t^{-2}R(t)_{0,2}$. `cut_positive_of_limit` accepts the full displayed candidate from [CutSpin.lean](CutSpin.lean), whose Gram identity and invertibility are proved. **The general limit is an explicit open hypothesis.**

For comparison with the first-wave argument, the block inverse on the complementary subspace gives $R=I-(I+S)^{-1}=S(I+S)^{-1}$ for its Schur complement $S$, wherever that complementary block is invertible. Hence $R-S=-S^2(I+S)^{-1}$. A quadratic leading term agrees in both formulations. This last comparison is an explanatory block calculation outside Lean.

[jet.py](jet.py) independently computes the side-two ordinary quadratic coefficient in real space for all seven paths. It solves the positive-root equations in the two active colors with transverse momentum zero and checks the full resulting four-spin block against the candidate. Entry $(0,2)$ is nonzero in all seven cases. This is exact finite symbolic evidence. It supplies no formal Taylor theorem, uniform gap, continuum limit, index congruence, or normalized source law at a vanishing denominator.
