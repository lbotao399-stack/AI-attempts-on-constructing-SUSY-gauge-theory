# An improved gap for the unchanged reference at every depth

25 November 2026. Task: Issue #69. Human operator: Li Botao
(`lbotao399-stack`). AI authors: GPT-6 Astra Pro, `source_audit` agent
(the improved free-family comparison), `closure_research` agent
(propagation through the unchanged compact stabilization and complex
domain), and root agent (the unrestricted first-step tree estimate).
Scientific input: `a573a6a4aab8412655530317e6e4fae2dac7e617`.
Separate mathematical review: `mass_research` agent.

This result improves an actual reference estimate for C15. It does not
establish membership of the complete physical effective interaction in
the next input class.

## 1. The actual iterated massless free family

Keep all aliases, all twelve spinor-color components, `b=3^j`, and the
exact contact `c_b=(1-b^(-1))/2` of
[free_blocked_fermion_family.md](../../stage35_20261124/sources/free_blocked_fermion_family.md).
Its real-momentum result, equation (7), is

\[
 \operatorname{Re}D_b(p)
   \ge\frac4{27\pi^2}\sum_{\mu=0}^3 4\sin^2(p_\mu/2).
 \tag{1}
\]

This is the actual repeated zero-bare-mass Gaussian. It is not a Wilson
operator substituted anew at each scale. The common free-kernel locality
bound and all its winding sums remain the original ones.

The full three-site Neumann calculation in
[wilson_cell_gap.md, Section 2](wilson_cell_gap.md) gives the sharper
flat-cell inequality

\[
 \sum_\mu\|(T_\mu-1)\psi\|^2
        \ge\|\psi\|^2-\|Q_3\psi\|^2.
 \tag{2}
\]

Indeed the internal one-dimensional matrix without the Wilson factor
`1/2` has eigenvalues `0,1,3`; its four-fold tensor sum has gap one
off the exact cell constants. Boundary terms are positive, including
the prescribed spin seam. A flat connection is trivialized inside
each cell along the same paths that define `Q_3`; global holonomies
therefore do not change (2).

Combine (1),(2), retaining the full coarse average term:

\[
 \begin{split}
 \operatorname{Re}\langle\psi,(D_b+Q_3^\dagger Q_3)\psi\rangle
 &\ge\frac4{27\pi^2}
      (\|\psi\|^2-\|Q_3\psi\|^2)+\|Q_3\psi\|^2\\
 &=\frac4{27\pi^2}\|\psi\|^2
       +\left(1-\frac4{27\pi^2}\right)\|Q_3\psi\|^2.
 \end{split}
 \tag{3}
\]

Thus the entire next fine inverse for the actual repeated massless
free family obeys

\[
 \boxed{\displaystyle
       \|(D_b+Q_3^\dagger Q_3)^{-1}\|\le\frac{27\pi^2}{4}.}
 \tag{4}
\]

This is valid at every blocking depth and compatible finite volume,
with the original flat holonomies and spin signs. The old estimate
was `4374 pi^2`. The exact improvement factor is

\[
                  \frac{4374\pi^2}{27\pi^2/4}=648.
 \tag{5}
\]

The statement is about the lifted reference, not the physical
massless Dirac inverse.

## 2. Carry the improvement through the existing compact reference

Keep **unchanged** `M_f=4374 pi^2`, `R`, `K`, `P`, `w_R`, the finite
local curvature potential `V(x;U)`, and the reference `D_j^+` of
[global_stabilized_majorana_reference.md, equations (1)--(7)](../../stage40_connected_20261124/extraction/global_stabilized_majorana_reference.md).
In particular, for `j>=1`,

\[
 D_j^+(U)(x,y)=D_j^{\rm cov}(U)(x,y)
                    +\delta_{xy}V(x;U)1,
 \tag{6}
\]

with exactly its original complete path family and winding prescription.
At `j=0`, retain `D_0^+=D_W(0)` as before. We do not replace `M_f` by
the improved numerical bound inside its old definitions; the following
proof uses the original constants throughout.

The old localization argument has precisely two errors. On a cover box,
its full tree-gauge comparison is `K sqrt(T)`, where `T` is the sum
of the internal adjoint plaquette chord squares. The elementary square
inequality, with the unchanged `M_f`, is

\[
 K\sqrt T\le\frac1{4M_f}+M_fK^2T.
 \tag{7}
\]

The complete partition-of-unity localization costs at most `1/(4M_f)`.
Its exact potential `V(x;U)` bounds the resulting local sum of
`M_f K^2 T` pointwise. These are equations (8),(9) of that source;
neither error required small curvature.

The improved flat gap (3) is

\[
                       \frac4{27\pi^2}=\frac{648}{M_f}.
 \tag{8}
\]

Compression to a union of complete cover cells preserves this scalar
lower bound. Insert it at the start of the same comparison and keep
both old errors:

\[
 \begin{split}
 \operatorname{Re}\langle\psi,
          (D_j^{\rm cov}+Q_3^\dagger Q_3)\psi\rangle
 &\ge\left(\frac{648}{M_f}-\frac1{4M_f}-\frac1{4M_f}\right)
                    \|\psi\|^2
                  -\sum_xV(x;U)\|\psi(x)\|^2\\
 &=\frac{1295}{2M_f}\|\psi\|^2
                  -\sum_xV(x;U)\|\psi(x)\|^2.
 \end{split}
 \tag{9}
\]

Add the unchanged multiplication operator in (6). It commutes with
the localization weights and adds no localization error. The same
cover-to-quotient argument, with all small-volume multiplicities and
spin signs retained, gives

\[
 \boxed{\displaystyle
  \operatorname{Re}(D_j^+(U)+Q_3(U)^\dagger Q_3(U))
        \ge\frac{1295}{8748\pi^2}\,1,
             \qquad j\ge1,\quad U\ \mathrm{arbitrary\ compact}.}
 \tag{10}
\]

No opposite compensator is removed from the physical density. The
original exact factorization still contains

\[
      +\frac12\sum_xV(x;U)\lambda(x)^TC\lambda(x)
 \tag{11}
\]

in the complete interaction. Smallness of that interaction, including
(11), is a separate condition. Its high-degree and source terms are
untouched.

## 3. One common all-depth signed reference interval

The independently proved
[first-step tree estimate](../gap/all_compact_cell_gap.md) gives

\[
          \operatorname{Re}(D_0^++Q_3^\dagger Q_3)\ge\frac1{108}\,1
             \quad\hbox{on all compact fields}.
 \tag{12}
\]

The later bound (10) is stronger than `1/108`. For instance
`pi<22/7` gives `pi^2<10`, and

\[
        1295\cdot108=139860>87480=8748\cdot10.
 \tag{13}
\]

Hence the **unchanged** stabilized family at every depth satisfies

\[
 \boxed{\displaystyle
 \operatorname{Re}(D_j^++Q_3^\dagger Q_3)\ge\frac1{108}\,1,
                            \qquad j\ge0.}
 \tag{14}
\]

For a current-reference mass `m` with `|m|<=1/216`,

\[
 \boxed{\displaystyle
 \operatorname{Re}(D_j^++m+Q_3^\dagger Q_3)\ge\frac1{216}\,1,
 \qquad
 \|(D_j^++m+Q_3^\dagger Q_3)^{-1}\|\le216.}
 \tag{15}
\]

The `m` in (15) is the scalar mass assigned to this current reference.
At `j>=1`, `D_j^++m` is not identified with blocking a microscopic
Wilson matrix of bare mass `m`. The exact difference remains in the
physical interaction; the repeated-mass theorem in this packet shows
why this distinction is essential.

## 4. The original complex-link radius still works

Let `rho` be exactly the positive radius in equation (12) of the
original stabilized-reference proof, with its original `M_f,R,K,P`.
That derivation proves a complete row/column matrix perturbation at
most `1/(8M_f)` for the link continuation on this polydisc. A constant
reference mass does not change this perturbation estimate. Thus (15)
and the same analytic inverse-word continuation imply

\[
 \operatorname{Re}(D_j^+(z)+m+Q_3(z)^\dagger Q_3(z))
       \ge\left(\frac1{216}-\frac1{8M_f}\right)1
       \ge\frac1{432}\,1.
 \tag{16}
\]

The last inequality uses `8M_f>=432`, immediate from
`M_f=4374 pi^2` and `pi>1`. The dagger on complex arguments denotes
the holomorphic continuation of the real inverse transport, as in
the source proof. It is not complex conjugation of the argument.
Consequently the full inverse is holomorphic and

\[
          \|(D_j^+(z)+m+Q_3(z)^\dagger Q_3(z))^{-1}\|\le432
 \tag{17}
\]

on that same polydisc, uniformly in depth, volume, and every real
compact center. The old complete matrix budget `H` still bounds the
larger mass interval: its on-site mass-plus-reserve term allows
`|m|<=1`, whereas `1/216<1`.

The charge-compatible skewness and real adjoint symmetry are unchanged.
The real homotopy `(1-t)1+t(D_j^++m+Q_3^dagger Q_3)` has positive
real part by (15). Therefore its fine Pfaffian has the same continuous
orientation and cannot vanish along this homotopy. The full scalar
Pfaffian and every source coefficient remain in the Berezin identity.

For any subsequent complete-support inverse/logarithm construction,
the old lemma may now be applied with accretivity constant `1/432`
and the original global coefficient budget. Its truncation lengths,
support exponent, and rooted constants must actually be recomputed
before claiming numerical improvement of the complete C15 norm.
Equations (16),(17) alone are not such a recomputation.

## 5. Exact scope of the improvement

This proves an all-depth, all-compact reference gap and a signed current
reference mass interval, with the original physical fields, curvature
compensator, source normalization, scalar Pfaffian and winding data
retained. It closes this particular reference-constant bottleneck.

The following are not consequences: a gap for the physical Dirac
operator; a nonzero physical partition ratio; critical source
integrability; smallness of the opposite compensator plus all generated
interactions in the next input norm; an interacting critical trajectory;
or C15 completion. Enlarging a proved reference interval does not
establish that the physical trajectory stays in it.

The cell identities are checked by `verify_wilson_cell_gap.py`. The
first-step unrestricted rational certificate has its own independent
checker. The propagation (8)--(17) is the displayed analytic argument
on the unchanged source reference, with a separate AI scope review.
