# A paid spin-structure defect for the complete bare Majorana determinant

Human operator: Li Botao. Author: coordinating ChatGPT, GPT-6 Astra Pro.
Date: 25 November 2026, America/Los_Angeles. Issue [#136][issue],
Cliff40-02, Wilson–Majorana, unchanged C15 criterion.

This is a separate positive estimate beside the centered-origin obstruction
in this packet. It controls changing fermion boundary signs at a **fixed
centered blocking geometry**. It does not make a fixed block origin invariant
under unit fine translations, and does not assert admission of an interacting
generated operator. No field, spinor, color, determinant, or winding sector is
discarded.

## 1. Exact input, signs and orientation

Use the original centered ratio-three average and the original bare
fluctuation operator

\[
 M=D_W(m;U)+aQ^{\mathsf T}Q,\qquad
 Q_{Xx}=\frac19\Pi(X\leftarrow x),\qquad a>0.
 \tag{1}
\]

Every \(\Pi\) is the complete average over shortest centered paths, including
its transported fermion boundary sign. The four spinor and three adjoint color
coordinates are retained. A fine period is divisible by three and is at least
six. Compare any two choices of periodic/antiperiodic signs on this same
torus, with the same gauge field, mass, block geometry and site ordering.
Write \(N\) for the smallest period in a direction where the two choices
differ. If they do not differ, every difference below is zero.

The imported bare estimate is

\[
 \operatorname{Re}M\ge\gamma I,
 \qquad \gamma=m+\min(a,1/54)>0.
 \tag{2}
\]

Its exact source is [the connected-Majorana note, Section 7, (35)][gap],
using the complete centered Poincare inequality. The proof uses unitary
edge transport and the consistent signs along each block path. It is
unchanged by replacing one flat boundary-sign system with another.
Consequently (2) holds for both operators. The independent bare bound is

\[
 \|M\|\le 8+|m|+a.
 \tag{3}
\]

For (3), each Wilson directional hopping is a unitary operator on the full
spinor space: the two opposite spinor eigenspaces use the two mutually
adjoint edge transports. Thus each of the four directional Wilson
differences has norm at most two. The complete block average is a
contraction, so \(\|Q^{\mathsf T}Q\|\le1\).

The real Majorana class is that of the [W2 reality/source theorem][reality].
Use the same oriented Berezin basis for both sign systems. Accretivity and
continuous increase of \(m\) fix the Pfaffian sign to its common large-positive-
mass value. The following logarithms are therefore logarithms of this
positive oriented Pfaffian. Without that real-class input, the same proof
only bounds the logarithm of its absolute value; a complex phase is not
recovered from \(M^\dagger M\).

## 2. Finite words and exact cancellation before winding

For this section set

\[
 q=1-\frac{\gamma^2}{(8+|m|+a)^2},\qquad
 T=I-\frac{M^\dagger M}{(8+|m|+a)^2},\qquad
 p=\left\lceil\frac N{16}\right\rceil.
 \tag{4}
\]

These are an auxiliary contraction, its full operator and an integer
winding threshold; they do not replace the Wilson action or the blocking
map. Equations (2)–(3) give \(0\le T\le qI\) and \(0<q<1\).
The complete \(Q^{\mathsf T}Q\) is a sum of transported path words of length
at most eight. A word in \(T\) has length at most sixteen. The identity,
mass terms, spinor matrices, and every pair of shortest paths are included.

A diagonal word in \(T^n\) lifts to a path from \(x\) to \(x\) plus an
integer vector of periods. Its flat fermion sign is the product of the
boundary signs to those winding powers. If \(16n<N\), the winding number
in every direction where the two structures differ is zero. Its signs
are identical. Hence, as an **identity in every compact gauge link**,

\[
 \operatorname{tr}_{\mathrm{spin,color}}(T_1^n)_{xx}
 =\operatorname{tr}_{\mathrm{spin,color}}(T_2^n)_{xx},
 \qquad 0\le n<p.
 \tag{5}
\]

The subscripts 1 and 2 label only the two sign systems. Equation (5) is
termwise in the complete finite path sum, so any finite ordered real gauge
derivative preserves it. It makes no use of cyclic trace rearrangements,
commuting gauge derivatives, translation invariance, or an Abelian gauge
background. At \(n=p\) the equality is not asserted.

## 3. A local logarithm with an explicit winding price

The full dimension at each site is twelve. Define the local determinant
logarithm by the convergent full matrix-power series

\[
 \ell(x)=3\log\bigl((8+|m|+a)^2\bigr)
 -\frac14\sum_{n=1}^{\infty}\frac1n
       \operatorname{tr}_{\mathrm{spin,color}}(T^n)_{xx}.
 \tag{6}
\]

Since \(\det(M^\dagger M)=|\det M|^2\), the Majorana factor is exactly
\(1/4\), and

\[
 \sum_x\ell(x)=\log|\operatorname{Pf}(CM)|.
 \tag{7}
\]

The fixed charge-conjugation matrix has unit determinant modulus. The
oriented positive convention of Section 1 removes the absolute value.
The original factor \(\operatorname{Pf}(aC_{\rm coarse})\), if included in
the normalized body multiplier, is the same in both sign systems and
cancels in their difference. It is not omitted from either multiplier.

For every site, (5), \(\|T^n\|\le q^n\), and the complete twelve-dimensional
trace give the volume-independent bound

\[
 \boxed{\quad
 |\ell_1(x)-\ell_2(x)|
 \le 6\sum_{n=p}^{\infty}\frac{q^n}{n}
 \le\frac{6q^p}{p(1-q)}.
 \quad}
 \tag{8}
\]

The global logarithm obeys (8) multiplied by the number of fine sites.
It is extensive. In particular, (8) does not assert a global multiplier
close to one uniformly in volume.

## 4. Ordered gauge derivatives, with the complete tail

Take two real left-invariant gauge directions. Let \(u\) and \(v\) be the
maxima over links of the operator norms of their adjoint generators.
They are directions in the original compact gauge variables, not momentum
derivatives. Every derivative of one transported path sums over its links;
the second ordered derivative sums over all ordered pairs, including two
hits on the same link. With the ratio-three path lengths in Section 2,

\[
 \|\partial_u M\|\le (8+8a)u,
 \qquad
 \|\partial_v\partial_u M\|\le(8+64a)uv.
 \tag{9}
\]

For the block term this follows either from the complete path-pair sum,
whose row and column sums are at most one, or from differentiating the
two factors of \(Q\). Each single \(Q\) path has length at most four,
so the first and second complete \(Q^{\mathsf T}Q\) bounds are eight and
sixty-four. The Wilson part has eight directed hopping terms, each of norm
at most one. These bounds deliberately retain both orientations.

By differentiating the full normal square, (9) gives

\[
 \|\partial_u T\|
 \le\frac{2(8+8a)}{8+|m|+a}u,
 \tag{10}
\]

\[
 \|\partial_v\partial_u T\|
 \le\left[
 \frac{2(8+64a)}{8+|m|+a}
 +\frac{2(8+8a)^2}{(8+|m|+a)^2}
 \right]uv.
 \tag{11}
\]

The first derivative of \(T^n\) has \(n\) ordered terms. Its second
derivative has \(n\) terms containing \(\partial_v\partial_u T\) and
\(n(n-1)\) terms containing one first derivative in each direction.
Thus (5) and (10)–(11) imply

\[
 |\partial_u(\ell_1-\ell_2)(x)|
 \le\frac{12(8+8a)}{8+|m|+a}\,
       \frac{q^{p-1}}{1-q}\,u.
 \tag{12}
\]

The complete second derivative is bounded by

\[
 \begin{split}
 |\partial_v\partial_u(\ell_1-\ell_2)(x)|
 \le{}&6uv\left[
 \left(\frac{2(8+64a)}{8+|m|+a}
       +\frac{2(8+8a)^2}{(8+|m|+a)^2}\right)
       \frac{q^{p-1}}{1-q}\right.\\
 &\left.\hspace{18mm}
 +\frac{4(8+8a)^2}{(8+|m|+a)^2}
       \sum_{n=\max(p,2)}^{\infty}(n-1)q^{n-2}\right].
 \end{split}
 \tag{13}
\]

There is no unspecified constant in the last sum:

\[
 \sum_{n=\max(p,2)}^{\infty}(n-1)q^{n-2}
 =\begin{cases}
 (1-q)^{-2},&p=1,\\[1mm]
 \displaystyle
 \frac{(p-1)q^{p-2}}{1-q}
 +\frac{q^{p-1}}{(1-q)^2},&p\ge2.
 \end{cases}
 \tag{14}
\]

Uniform convergence of the differentiated series follows from these
summable majorants and the common compact-field gap. The second ordered
derivative need not equal its reversed order; (13) applies to each
ordering separately. It therefore retains the commutator terms required
by the original real-gauge derivative convention.

## 5. What this repairs, and what it does not establish

At \(m=0,a=1\), the actual all-compact bare supplier gives exactly

\[
 \gamma=1/54,\qquad q=236195/236196,\qquad p=\lceil N/16\rceil.
 \tag{15}
\]

Thus changing the spin structure has a computable vanishing *local*
determinant effect as the changed period tends to infinity. Under a signed
coordinate permutation, compare the operator at the transformed gauge
field with the transformed spin structure first; that identity is exact.
Equations (8), (12), and (13) then bound the cost of returning to the fixed
thermal spin structure, whenever the same centered block geometry is
preserved by that permutation.

This is a constructive boundary-sign replacement at the bare determinant
interface. It does not prove:

- unit fine-translation invariance of a fixed centered raw block;
- a corresponding bound for the complete interacting body/soul output;
- the effective-operator gap and finite/path-weighted range after arbitrary
  renormalization depth;
- a thermal anisotropic counterterm equal to zero at fixed volume;
- the original October `Rep`, `Intake`, or full reset supplier.

The first obstruction is separate and can survive at arbitrarily large
periods. The later operator generally has infinite range; applying this
argument there requires an actual weighted path decomposition and a
replacement paid winding tail. None is inferred merely from endpoint
decay of its inverse. The complete source and axial/breaking identities
retain their original scope; no source-integrability claim is deduced
from a source-free determinant estimate.

## 6. Verification scope

`verify_thermal_winding_bound.py` checks the tail identities, the stated
bare constants, and exact full four-dimensional free Wilson normal-square
trace moments for all five choices of no antiperiodic direction or one
antiperiodic direction. Its finite matrix control uses an identity block
and period four, explicitly a control of the finite-range trace identity;
it does not stand in for the analytic ratio-three application. All four
spinor and three adjoint-color coordinates are counted. The first three
trace moments in this control agree, while the thermal minus periodic
fourth moment is exactly \(-78048/390625\). This is a nonzero winding
control, so the verifier does not accidentally certify equality of all
moments. The universal threshold from the path-range bound is two in
this control; the additional cancellation at orders two and three is
retained and is not assumed for a general compact background.

No Lean build or formal verification is claimed. The all-volume estimates
are the written proofs above, with the imported bare gap explicitly cited.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/136
[gap]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/october_route_20261125/w5_soul_step/fermion/connected_majorana_log.md
[reality]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/body_soul/reality_and_complete_sources.md
