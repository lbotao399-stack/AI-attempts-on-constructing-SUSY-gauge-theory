# Adapter for the frozen #1639 project

These are consumer interfaces for the assembled tree at
[port f16318c1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal)
over [donor 986dd35e](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0).
All file and line references in this note refer to the assembled output,
under YM/CF unless stated. [pins.json](pins.json) separates original
Git blobs from assembled SHA-256 hashes. No upstream source is included.

## 1. Identify the actual color basis

The port's SU.Slot is the single copy of a complex symmetric square,
not a real coordinate basis on its face. Use
[Matter/Rep.lean](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal/overlay/YM/CF/Matter/Rep.lean)
(assembled lines 25–56, 75–130), SU.fund, SU.each, SU.triple and
SU.matter. Set $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
Represent a symmetric matrix $Y$ as $(Y_{11},\sqrt2Y_{12},Y_{22})$.
The induced action is $Y\mapsto gYg^T$. For the real color axes
$X_j=-i\sigma_j/\sqrt2$, let $B_c$ have the coordinates of $X_jJ$ as
columns. Explicitly
$$
 B_c=\begin{pmatrix}i/\sqrt2&1/\sqrt2&0\\0&0&-i\\-i/\sqrt2&1/\sqrt2&0\end{pmatrix}.
$$
The fundamental identity $gJg^T=J$ gives
$\mathrm{Sym}^2(g)B_c=B_c\operatorname{Ad}(g)$. The scalar change
from $-i\sigma_j/2$ cancels in the adjoint matrix.
For $P=$ SU.Pair.pairing in Matter/Pair.lean 23–32, 52–64,
$B_c^\dagger B_c=B_c^T P B_c=I_3$ and $\det B_c=-1$.
These identities are also checked directly for a symbolic real
quaternion in [check_source.py](check_source.py).

Repeat $B_c$ once per site and spin to obtain $T$. Its determinant
is $(-1)^{4N^4}=1$. Thus in port coordinates use
$C_p=\mathrm{spinJ}^{-1}\Gamma\otimes P$ with site identity,
$D_p=TDT^\dagger$. Then $T^TC_pD_p T=CD$ also after the mass
deformation. Pull each real-basis test row $v^T$ across as $v^TT^\dagger$.
The transpose is bilinear in the skew form. Entrywise real color
identities without this basis change would give the wrong charge form.
In the real basis the two spin blocks of $C$ have opposite sign.
The spin/color shuffle per site has 18 inversions, and $\mathrm{Pf}(C)$
on all sites is $(-1)^{3N^4}=1$ because $N$ is even. At $m=1$ this
fixes the single global orientation. The matrix used at $m=0$ has
the same orientation, even on singular components.

## 2. From transports to the full matrix

| Assembled declarations | Required instantiation and boundary |
|---|---|
| YM/Lattice/Site.lean 17–20, Lattice/Frame.lean 23–46, 63–76 | Use positive even side $N$, the residue representatives $0,\ldots,N-1$, all four axes, signed forward shifts of Lat.frame SU.matter U cut, and their adjoints. Lat.Tx has the order site, spin, color. Use the declared **fine** link on each bond. Do not insert the donor's doubled-link refinement. |
| Lattice/Cliff.lean 14–66, Operator/Gap.lean 22–48, 72–86 | The spin matrices are gammaOp, grading and spinJ. The signed shift tuple enters WilsonFrame.H0 and H at dimensionless mass one. |
| Lattice/Frame.lean 90–124, Lattice/Overlap.lean 14–26, 52–63 | The corrected fundamental chord $\le1/120$ implies represented defect $\le1/60$ by the tensor square. Lat.band supplies Safe. Use Safe.polar_square, Safe.polar_star and **all columns** of WilsonFrame.overlap. The identity overlap_action on the projected columns alone does not define this integral. |
| Fock/Coord.lean 15–20, Fock/Pairs.lean 13–16 and 54–57, Fock/Laplace.lean 33–43 | Use Fock.pf of the charge-skew matrix on unfilled slots. The vacuum on the empty set is Fock.paired_vac. Fock.pf_spread is the row expansion. |
| BProof/Wick/Quest.lean 14–30, BPress/Pf/Wick.lean 28–46 | The normalized recursion Scores has empty value one. The quotient in wick needs its separate nonzero overlap for wick.one. Applying such a recursion to an arbitrary singular untreated Majorana vacuum would silently change the empty value. No transfer of its positivity premises is made. |

**Link lifts.** For any binary bond cochain $e$, put
$U'_a=(-1)^{e_a}U_a$ and $B'=B+de$. The represented links agree
entrywise since their action is quadratic. The independent fermion seams
stay in place. The shifts, their adjoints, Wilson matrix, spectral sign,
$D_m$, kernel projectors and all fixed-basis skew matrices agree.
The function buildCD in [Lift.lean](Lift.lean) is to form $C_pD_p$
from precisely these signed hops. Its type allows an arbitrary function
of that tuple because no other gauge datum can enter this construction.
The spin identity in each hop is factored out. The one-copy factor
Fin 1 is suppressed, and ZMod residues are reindexed by Fin N.
The theorem lift_invariant proves equality of the full matching
expansions after the ordered rows have been pulled back. It requires
only $(-x)(-y)=xy$ for the hop identity. It does not assert that arbitrary
link-dependent rows coincide without transport.

Corrected fundamental faces and product Haar are preserved by this
bijection. Transport every spectator and source path with it. A fundamental
path acquires $(-1)^{\sum_{a\in\gamma}e_a}$ counting multiplicities.
This applies also to the massive equation rows and the subtraction.
Thus each integrated coefficient obeys the change-of-variables identity,
including the constant saturated terms. A closed sign change can affect
fundamental winding holonomy while leaving $B$ fixed. A coboundary of
bond signs has zero period on every closed two-cycle. It cannot relate
different six-bit flux classes. Moving a fermion cut instead is a site
sign congruence on all twelve slots, with determinant one per site, and
requires the corresponding row transport. None of these operations
permits a new spin structure or a common partition weight for inequivalent
backgrounds.

## 3. A checked client boundary for Fock.pf

[Majorana.lean](Majorana.lean) and [Laplace.lean](Laplace.lean) make the
coefficient and evaluation stages separate. The laws in Laws and
EvalLaws are ordinary additive and multiplicative identities of $\mathbb C$.
To build a port client instantiate $I$ with the actual finite slot type
or reindex by the increasing enumeration in Fin $(12N^4)$. Use a linear
order transported from site, spin and color in that order. Choose
$A=C_pD_p$ and $C=C_p$, and set $A_m=A+(C-A)m$ entrywise.

* For a strictly increasing list xs, let read xs w be $w$ times
  Fock.pf $A_m$ on xs.toFinset. Set valid to strict increase. The
  proposition LaplaceInput asks for closure under deletion, the empty
  value, and the one-row recursion. Its proof in the port needs
  skewness of $A_m$ and the list-to-finset enumeration.
* For closure, each choice removes a single slot of the tail, retaining
  order. On a strictly increasing list its position is unique. At the
  first slot the parity in pf_spread is $+1$. For a chosen partner at
  zero-based tail position $j$ the tail parity is $(-1)^j$. This is
  exactly choices.odd by induction down the tail. Reindexing the finite
  sum gives LaplaceInput.row after absorbing the sign into $w$.
  The empty case is paired_vac. This is the mathematical bridge, with
  the reindexing and port instance still to be elaborated against YM.
* With these premises, laplace_eval identifies evaluation of the
  independent coefficient recursion with read on every list of length
  $2d$. The checked laplace_saturation then gives the transform at
  arbitrary $m$. For source rows use ordered_transform on the same
  signed minors with $d=K-r$. Its weights are arbitrary coefficient tests,
  so unitAt $k$ gives (B) in [identity.md](identity.md) by the finite
  difference formula. No inverse or limiting mass is used.
* To invoke odd_bridge in [Spectral.lean](Spectral.lean) the client must
  also supply the A09 congruence and equality of the vacuum coefficients
  to the spectral product. In coeff the input list contains one squared
  singular value per nonreal quartet. The symbols p and n in allowed
  count chiral **pairs**. The spectral identity, positivity and the
  smooth-index comparison are mathematical inputs, outside the Lean
  transfer theorem.

The standalone files have no dependency on the port namespace. This
keeps the same source usable on 4.19 and 4.32. The audit covers these
files only. See [the receipt](receipt.md) for the unbuilt direct imports.
