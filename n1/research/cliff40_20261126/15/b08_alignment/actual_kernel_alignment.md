# Actual October predictions and a normalized alignment tail

25 November 2026, Pacific time. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Issue 149, Cliff40-15; Wilson–Majorana contribution toward B08.
Continuation input: PR166, `ba1906d3a787dd9e1a6137e9a1fffe980f33e77b`.
Observed main: `d7bd2c16ec772371aa3fbef24efab61c61e97b0a`.

## 1. Claim and exact physical scope

The actual October gauge kernel has a finite-patch, all-tag alignment
estimate. This note proves it directly from its original minimizing
frame, axial frame, predictor and normalized noise definitions. It then
supplies a quantitative nonempty domain for the complete two-step
fermion gap proved in [Alignment]. The original fine and intermediate
fields, all tags, both signs of the admitted bare mass, the thermal
spin sign, and all scalar normalizers remain present.

The fine-field neighborhood is an assumption on which the estimates
hold. Its complement is not removed from the physical integral. This
note does not estimate that fine-field complement, the complete
Pfaffian-weighted gauge denominator, or the interacting bare trajectory.
In particular, the noise estimate below is not asserted to remain a
probability estimate after arbitrary fermionic or terminal-gauge
reweighting. The companion [repair note](bad_alignment_pfaffian_repair.md)
treats those weights with explicit additional costs.

The source is the October submission at
`yang-mills-group/YM`, `b379615f559643d30b49fb2e05e1efb83d755fc8`.
Its [`Patch.lean`][Patch] gives the radius, frames, cost and predictions; its
[`Block.lean`][Block] gives the exact likelihood sum and normalized product
noises. We assume its original `Branches` hypothesis. We specialize
the matrix group to fundamental SU(2), with normalized probability
Haar measure, with the original [`price` and `chord`][Group]. This is
the October centered block map, not the earlier
increasing-coordinate forest/81-path gauge map.

Write \(L\) for the source's integer block ratio, \(J\) for its patch
order and \(R=(J+3)L\) for its patch radius. There are exactly

\[
                         (2R+1)^4
\tag{1}
\]

points in the patch. Its paths order the four coordinate directions;
the distance between two patch points is at most \(8R\). Let \(U_0\)
be any flat fundamental gauge connection, including arbitrary allowed
holonomies, and \(V_0\) its ordered ratio-\(L\) blocked connection in
the same root frames. Assume that, on every fine link used in the
patches and connectors in question,

\[
                  \|U_e-U_{0,e}\|_{\mathrm{op}}\le\epsilon.
\tag{2}
\]

Here the norm is the fundamental complex operator norm. For two SU(2)
matrices it is also their Hilbert–Schmidt distance divided by
\(\sqrt2\), so the ordinary Hilbert-space variance identity applies.
The global version of (2) is sufficient. The local version uses the
two endpoint patches and the intervening connector paths of each
tested coarse bond. Every assertion is gauge covariant under the same
endpoint gauge transformations of \(U\) and \(U_0\).

## 2. Every original frame is controlled

Telescoping a product of unitary links gives, for every path of length
\(\ell\),

\[
          \|U(\text{path})-U_0(\text{path})\|_{\mathrm{op}}
                       \le\ell\epsilon.
\tag{3}
\]

This includes repeated links and seam crossings. Flatness on the cover
makes the reference transport between the same lifted endpoints
independent of the coordinate order.

For a patch rooted at its center, let \(h_0(x)\) be reference parallel
transport from its center to \(x\). Its value at the center is the
identity. The source's `via` for this trial frame is the identity at
\(U_0\), and (3) bounds its distance from the identity at \(U\) by
\(8R\epsilon\). The source's price is exactly half the squared
normalized chord. Consequently the actual selected minimizing frame
\(h\), whenever that branch is used, obeys

\[
\begin{split}
 \operatorname{score}(U,h)
 &\le\operatorname{score}(U,h_0)
 \le\frac{(8R\epsilon)^2}{2},\\
                         h(0)&=I.
\end{split}
\tag{4}
\]

For this paragraph only, put \(k_x=h(x)h_0(x)^{-1}\), and let
\(\overline k\) denote the arithmetic mean of these matrices over
all patch points. These are proof variables, not new physical fields.
At \(U_0\), `via` equals \(k_xk_y^{-1}\). Minkowski's inequality for
the finite uniform average over both endpoints and coordinate orders
therefore gives

\[
\begin{split}
 \left[\frac{\sum_{x,y}\|k_x-k_y\|_{\mathrm{op}}^2}
                  {(2R+1)^8}\right]^{1/2}
 &\le\sqrt{2\operatorname{score}(U,h)}+8R\epsilon\\
 &\le16R\epsilon.
\end{split}
\tag{5}
\]

The norms in (5) equal normalized Hilbert–Schmidt norms; use that
Hilbert norm for differences involving the mean below. The exact
pairwise variance identity and \(k_0=I\) imply, for every \(x\ne0\)
(the assertion at the center is zero),

\[
\begin{split}
 \|k_x-I\|_{\mathrm{op}}^2
 &\le2\|k_x-\overline k\|_{\mathrm{HS}/\sqrt2}^2
       +2\|k_0-\overline k\|_{\mathrm{HS}/\sqrt2}^2\\
 &\le2\sum_y\|k_y-\overline k\|_{\mathrm{HS}/\sqrt2}^2\\
 &=\frac1{(2R+1)^4}\sum_{y,z}
                        \|k_y-k_z\|_{\mathrm{op}}^2.
\end{split}
\tag{6}
\]

Thus every selected minimizing frame satisfies

\[
              \|h(x)-h_0(x)\|_{\mathrm{op}}
                    \le16R(2R+1)^2\epsilon.
\tag{7}
\]

For the other branch the source uses
\(h(x)=\operatorname{axial}(t,0)^{-1}\operatorname{axial}(t,x)\).
The two paths have lengths at most \(4R\) and \(8R\), respectively.
Their reference product is \(h_0(x)\), so (3) gives the stronger

\[
              \|h(x)-h_0(x)\|_{\mathrm{op}}\le12R\epsilon.
\tag{8}
\]

Equations (7)–(8) cover every frame tag, including tags of zero
likelihood; no branch is discarded. No quantitative differentiability
of the selected minimizer or of the branch boundary has been assumed.

## 3. Every actual prediction is aligned

The original connector multiplies the two endpoint frames and the
straight length-\(L\) fine transport between them. Equations (3),
(7)–(8) yield, for every connector point and every pair of frame tags,

\[
 \|\operatorname{connector}(U,t,e)(x)-V_{0,e}\|_{\mathrm{op}}
      \le[32R(2R+1)^2+L]\epsilon.
\tag{9}
\]

Flatness is used only to identify the entire reference connector with
the single reference coarse link. The normalized convolution weights
in `Patch.weight` are nonnegative and sum to one. For a best predictor,
its original weighted cost does not exceed the cost of \(V_{0,e}\).
Minkowski's inequality for that exact weighted sum gives

\[
\begin{split}
 \|\operatorname{best}-V_{0,e}\|_{\mathrm{op}}
 &\le\left[\sum_x\operatorname{weight}(x)
          \|\operatorname{best}-\operatorname{connector}(x)\|^2
       \right]^{1/2}\\
 &\quad+\left[\sum_x\operatorname{weight}(x)
          \|\operatorname{connector}(x)-V_{0,e}\|^2
       \right]^{1/2}\\
 &\le2[32R(2R+1)^2+L]\epsilon.
\end{split}
\tag{10}
\]

If the best branch is not used, the prediction is an actual connector
value and already obeys (9). Hence for the source's full prediction
and every site/bond tag,

\[
\boxed{
 \|\operatorname{prediction}(U,t)_e-V_{0,e}\|_{\mathrm{op}}
       \le2[32R(2R+1)^2+L]\epsilon.
}
\tag{11}
\]

Conjugation on the traceless matrix realization of the adjoint has
\(\|\operatorname{Ad}u-\operatorname{Ad}v\|\le2\|u-v\|_{\mathrm{op}}\).
This follows by adding and subtracting \(uAv^\dagger\) in
\(uAu^\dagger-vAv^\dagger\), for a traceless matrix of unit
Hilbert–Schmidt norm. Therefore the corresponding full adjoint link
error is bounded by

\[
                     4[32R(2R+1)^2+L]\epsilon.
\tag{12}
\]

## 4. Exact normalized SU(2) noise and its full mask law

Retain the source's coupling \(\beta\ge0\) and strictly positive
`penalty`. Conditional on \(U,t\), the original noise variables
\(v_e=V_e\operatorname{prediction}(U,t)_e^{-1}\) have independent
probability densities

\[
 \frac{\exp[-\beta\,\mathrm{penalty}\,(1-\tfrac12\operatorname{ReTr}v)]}
      {\mathrm{penaltyZ}(\beta,SU(2))}\,dH(v).
\tag{13}
\]

This is the original denominator, not a replacement or an omitted
factor. In the usual polar angle \(0\le\theta\le\pi\), normalized
Haar has radial density \(2\sin^2\theta/\pi\), the price is
\(1-\cos\theta\), and the fundamental chord is
\(2\sin(\theta/2)\). For \(0<r<2\), define the following explicit
Haar cap only to state the exact probability:

\[
 \operatorname{cap}(r)=
 \frac{2\arcsin(r/2)-\tfrac12\sin(4\arcsin(r/2))}{\pi}.
\tag{14}
\]

The exact bad-noise probability for chord greater than \(r\) is

\[
 p=\frac{\displaystyle\int_{2\arcsin(r/2)}^\pi
             \sin^2\theta\,
             e^{-\beta\,\mathrm{penalty}(1-\cos\theta)}d\theta}
          {\displaystyle\int_0^\pi
             \sin^2\theta\,
             e^{-\beta\,\mathrm{penalty}(1-\cos\theta)}d\theta}.
\tag{15}
\]

It is independent of \(U,t,e\). On the bad set the price is at least
\(r^2/2\); on the smaller cap of radius \(r/2\) it is at most
\(r^2/8\). Applying these two inequalities to the original numerator
and denominator gives

\[
\boxed{
 p\le\min\left\{1,
     \frac{1-\operatorname{cap}(r)}{\operatorname{cap}(r/2)}
                e^{-3\beta\,\mathrm{penalty}\,r^2/8}\right\}.
}
\tag{16}
\]

For any specified set of coarse bonds the probability that all of
them are bad is exactly \(p\) to the number of specified bonds.
More strongly, if there are \(n\) coarse positive bonds and \(A\)
is the exact bad set, its probability is

\[
                            p^{|A|}(1-p)^{n-|A|}.
\tag{17}
\]

The source's likelihoods are nonnegative and sum to one. Summing every
tag leaves (17) unchanged. Integrating against any nonnegative fine
measure independent of these noises also leaves the mask law
unchanged, even if that fine measure is restricted to (2). Multiplying
by a joint fermion Pfaffian or conditioning on an additional terminal
gauge kernel requires a separate estimate and is not covered by this
last observation.

## 5. A supplied two-step fermion domain

Set \(L=3\), preserve the full signed mass cap
\(|m|\le1/2592\), and take

\[
 \epsilon\le\frac1{17856[32R(2R+1)^2+3]},\qquad
                         r=\frac1{8928}.
\tag{18}
\]

The fine adjoint error is at most \(2\epsilon\le1/2232\).
Equation (12) bounds every predicted adjoint-link error by
\(1/4464\). A good noise has adjoint error at most
\(2r=1/4464\). Thus every good intermediate link has total adjoint
error at most \(1/2232\) from its coherent flat reference.

If every noise is good, [Alignment, equations (26)–(30)] applies to the
complete joint matrix in the original fine and first retained
Majorana fields:

\[
 \mathcal L=
 \begin{pmatrix}
 D_W(m;U)+Q_1(U)^\dagger Q_1(U)&-\sqrt3Q_1(U)^\dagger\\
 -\sqrt3Q_1(U)&3I+Q_2(V)^\dagger Q_2(V)
 \end{pmatrix},
 \qquad
 \operatorname{Re}\mathcal L\ge\frac1{72}I.
\tag{19}
\]

Here \(Q_1,Q_2\) are the original centered all-shortest-path maps,
acting on every site, all adjoint colors and all four spinors. In
particular they are not silently replaced by coisometries. The exact
kernel scalars are \(3^{-6(V_1+V_2)}\), as in [Alignment], and its
complete source polynomial and Pfaffian orientation are unchanged.
The reference permits all flat holonomies and the original thermal
seam. The valid geometry \(144\to48\to16\) of [Alignment] is one
concrete instance. The gap (19) comes from that earlier theorem;
the newly supplied estimates here are (7), (11), (16) and the
actual-kernel admission in (18).

## 6. Remaining estimate and finite verification

Equations (16)–(18) quantify alignment under the actual first gauge
noise, conditional on a stated fine-field neighborhood. They do not
make the all-good event volume uniform: at fixed \(p>0\), its
probability is exactly \((1-p)^n\). Bad links must be retained and
estimated locally. The companion repair theorem gives their complete
inverse-free source cost and states separately the fixed-terminal
price and the remaining physical normalization problem.

The proof does not supply a fixed-output interacting Ward mass root,
its additive Wilson tuning trajectory, or its required source and
locality bounds through arbitrarily many steps. B08 and C15 remain
open, with no route-score change.

`verify_actual_kernel_alignment.py` checks the cap normalization and
its derivative, exact path-product and frame variance fixtures,
weighted predictor inequalities, the rational constants in (18)–(19),
and the complete finite bad-mask identity. Controls deliberately omit
the root anchor or the noise denominator and detect the failed
identities. These finite checks support only the stated algebraic
and geometric identities. They do not verify the full physical
lattice integral or a cutoff/volume limit.

[Alignment]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a54dff69a2ec245bcd1b545d6e632b6b2b43f5cb/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md
[Patch]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean
[Block]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean
[Group]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/MatrixGroup.lean
