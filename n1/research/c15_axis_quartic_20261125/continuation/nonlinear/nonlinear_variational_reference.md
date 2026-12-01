# Full nonlinear variational reference: a volume-uniform analytic chart at each finite depth

Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro, agent
quartic_reference_review. Date: 24 November 2026 (America/Los_Angeles).
Issue #68; Wilson–Majorana route, bounded C15 continuation. This is a new
proof submitted for separate review; no milestone change is requested.

Inputs are PR #71 at ff9f764c10e2c1f52717f777ba68581081936e0e,
the canonical branch at dc83e119eb1fd5ed4f85ca69f6e56087546cc824, and PR #82
at e51bd277c53871d6c9575017e9c8592c8a33c8f2. The classical action and the
nested-forest inequalities are imported from PR #53 at
e27bc520247e9b16d5e4d74d503b0c3f41e6364c:
gauge_running/variational_history.md,
gauge_running/variational_constant_curvature.md, and
history_scalar/physical_history_coercivity.md.

## 1. The reference and the new assertion

Keep the original complete variational recursion,
\[
 A_0=S_W,\qquad
 A_{i+1}(V)=\min_U\left[A_i(U)+4\sum_e
 \left(\sqrt{\det M_e(U)}
       -\tfrac12\operatorname{Tr}(V_e^{-1}M_e(U))\right)\right].
 \tag{1}
\]
Every \(M_e\) is the arithmetic mean of the actual 81 ordered paths.
All compact links and all intermediate histories occur in (1).

The existing global theorem already proves continuity, gauge invariance,
the terminal-link Lipschitz bound, the full classical rate interpretation,
and
\[
 A_j(V)\ge
 \frac{S_W(V)}
 {27^4\,48\cdot448\,(189\sqrt2/2)^2}.
 \tag{2}
\]
These are inherited conclusions, not new credit.

**New statement.** Fix any finite depth \(j\ge1\). About every flat terminal
field, including arbitrary commuting holonomies, the full action (1) has
a real analytic chart with positive radius independent of the torus volume.
Its complete Taylor series has an exponentially weighted, rooted local
coefficient bound independent of that volume. The constants below are
explicit and depend on \(j\). The chart describes the actual full compact
minimum, not only a stationary scalar restriction. Its quadratic term is
the full repeated gauge Hessian already used in the reference construction.

The constants deteriorate with depth. No depth-uniform chart, no global
analyticity away from these charts, and no physical prefactor or source
closure is asserted.

## 2. Complete coordinates and local derivative budget

Use the successive physical forest coordinates of the pinned coercivity
proof. At each level, the independent relative nonforest links have Pauli
coordinates \(w_i\); the terminal links have right Pauli coordinates about
the chosen flat terminal field. The forest change is an invertible gauge
coordinate change, with its gauge orbit restored. It does not eliminate
a physical color, holonomy, or momentum mode.

Assign a coordinate at any earlier level to its containing terminal cell.
An earlier link is reconstructed by its relative exponential and at most
one inherited staircase link at each later level. Thus every original
fine link is a word of at most \(j+1\) such factors. The following
conservative counts hold on the infinite cover and on every period quotient:

- A fine plaquette uses at most \(4(j+1)\) factors.
- A relative transition word uses at most \(20(j+1)\) factors: two
  connectors of length at most eight, a triple line, and the outgoing link.
- The union of all paths of one transition lies in two adjacent side-three
  cubes. At most 648 incoming oriented links and one outgoing link occur.
  Therefore at most \(2048(j+1)\) scalar Pauli coordinates occur in one atom.
- There are fewer than \(7\cdot81^j\) action atoms per terminal cell:
  \(6\cdot81^j\) fine plaquettes and
  \(4\sum_{s=0}^{j-1}81^s\) transitions.
- Fewer than \(32\cdot81^j\) internal scalar coordinates lie in one terminal
  cell. Coordinates in the same atom have terminal graph distance at most
  eight. All its cells lie in a box of at most \(17^4\) cells.
  Hence a given coordinate belongs to at most
  \(7\cdot17^4\,81^j\) atoms.

Repeated edge occurrences and small quotient tori only decrease the number
of distinct coordinates; their multiplicities stay in each word.

The following symbols denote numerical proof budgets, not additional fields:
\[
\begin{gathered}
 \rho_j=\frac1{256(j+1)},\quad
 d_j=2048(j+1),\quad p_j=32\cdot81^j,\quad R=8,\quad S=17^4,\\
 N_j=7\cdot17^4\,81^j,\qquad L_j=20(j+1).
\end{gathered}
\tag{3}
\]

For a word of length \(l\), the sum of absolute matrix Taylor coefficients
at coordinate radius \(\rho_j\) is at most
\(\exp(3l\rho_j/2)\). This follows directly by multiplying the exponential
series in all three Pauli directions, with matrix operator norms.

At zero relative coordinates every transition path equals the staircase
outgoing link. The mean determinant is one. Since the adjugate of a
two-by-two matrix is linear, its determinant is the normalized trace of
the mean times its adjugate. Consequently its nonconstant coefficient
majorant is at most
\[
 e^{57(j+1)\rho_j}-1
 =e^{57/256}-1
 \le\frac{57}{199}<\frac12.
 \tag{4}
\]
Here \(e^x\le(1-x)^{-1}\) for \(0\le x<1\) was used. The positive square
root therefore has its complete convergent binomial series. The majorant
of that square root is less than two. The relative trace word also has
majorant less than two. Every original Wilson or transition atom thus
has complete analytic majorant at most 16 on this polydisc.

This budget is uniform in the real flat center and its holonomies.
Inverse words are holomorphic inverses; no complex conjugation of the
complex coordinates is introduced.

In particular, at the center, the absolute row sum of the full internal
Hessian is at most
\[
 B_j=\frac{128N_jd_j}{\rho_j^2}.
 \tag{5}
\]
This follows from Cauchy's bound \(32/\rho_j^2\) for an atom's second
coordinate derivative, the coordinate count \(d_j\), and the incidence
count \(N_j\). The factor 128 is a conservative enlargement.

## 3. Full Hessian inverse, with all its spatial coefficients

The pinned nested-forest estimate gives
\[
 C_j=3408\cdot48\,j\,2706^{j-1}+54,\qquad
 c_j=\frac1{9\pi^2C_j},\qquad
 S_{\rm rel}(w)\ge c_j\|w\|_2^2.
 \tag{6}
\]
This is the relative-action estimate valid at curved terminal input. We
retain its displayed exponential constant throughout this proof. An
improved estimate for the unshifted actual history at a flat terminal
field does not replace (6) in the curved comparison below.

At a flat terminal field the relative action is the actual classical
history action. Its complete internal Hessian consequently satisfies
\[
 2c_j I\le \operatorname{Hess}_{w}S(0)\le B_j I.
 \tag{7}
\]
Every independent internal coordinate occurs in this matrix.

Set
\[
 q_j=1-\frac{2c_j}{B_j},\qquad
 a_j=\frac{-\log q_j}{4R}.
 \tag{8}
\]
Both are numerical proof parameters, with \(0<q_j<1\) and \(a_j>0\).
The full inverse is its convergent Neumann series
\[
 \bigl(\operatorname{Hess}_{w}S(0)\bigr)^{-1}
 =\frac1{B_j}\sum_{n=0}^{\infty}
 \left(I-\frac{\operatorname{Hess}_{w}S(0)}{B_j}\right)^n.
 \tag{9}
\]
No eigenspace is removed.

The matrix in the \(n\)-th term connects only cells at distance at most
\(Rn\). Its row Euclidean norm is at most \(q_j^n\). A row has at most
\(p_j(2Rn+1)^4\) possible entries. Cauchy–Schwarz therefore bounds its
absolute row sum by
\[
 \sqrt{p_j}(2Rn+1)^2 q_j^n.
 \tag{10}
\]
Attach a full lattice path to each infinite-cover displacement, retaining
every winding when periodizing. Its support has at most the displacement
length plus one cells. At support weight \(e^{2a_j|Y|}\), (8)–(10) give
the inverse row bound
\[
\begin{split}
 M_j=\frac{e^{2a_j}\sqrt{p_j}}{B_j}
 \bigg[
 &\frac{4R^2\sqrt{q_j}(1+\sqrt{q_j})}{(1-\sqrt{q_j})^3}
 +\frac{4R\sqrt{q_j}}{(1-\sqrt{q_j})^2}
 +\frac1{1-\sqrt{q_j}}
 \bigg].
\end{split}
\tag{11}
\]
The displayed geometric sums include the entire inverse.

At a nontrivial flat center, lift to the infinite cover and use flat
parallel transport between the same coordinate fibers. A path and another
path with the same lifted endpoints have equal transport. Periodization
retains all integer displacements and their actual winding transports.
This is the flat-background version of the same full matrix, not a reset
to a nearest-neighbor reference. Unitary transport preserves (10)–(11).

The absolute majorants can be chosen translation covariant even when the
chosen flat center is not translation invariant. In parallel color frames
on the cover, each coordinate-type entry of the flat Hessian and every
Neumann power is a scalar spatial entry times the three-color identity.
In the original frames, summing the absolute values over the three input
colors of one output row costs at most \(\sqrt3\) times that scalar entry.
There are at most \(p_j(2Rn+1)^4/3\) relative-link entries. Applying
Cauchy–Schwarz to those entries gives exactly (10) again. These
color-summed absolute row majorants, together with the uniform word
majorants of Section 2, depend only on the translated stencil and
coordinate types. The actual coefficients need not be translation
invariant. Every color remains in these bounds.
Color sums are taken within each spatial-support block before the
majorant is formed; the rooted support count does not distinguish color
labels. This ordering keeps the factor in (10) unchanged.

For locality, it is the absolute infinite-cover coefficients in (10)–(11)
that are used. Endpoint decay alone is not substituted for a support
statement: every such coefficient carries its complete connecting path,
and every original nonlinear atom retains the full union of its paths.

## 4. Complete analytic fixed point

For clarity, the analytic norm used here sums absolute Taylor coefficients,
weighted by the product of the coordinate radii and by \(e^{2a_j|Y|}\);
each coefficient carries a connected support \(Y\) containing its assigned
anchor. Take the supremum over anchors and full internal coordinate rows.
This is an anchored coefficient norm. Products have the usual submultiplicative
bound because their supports meet at the anchor; for local atoms include
the box of at most \(S\) cells joining their argument anchors.

Terminal right-link coordinates are assigned both endpoints of their
edge. Their coefficient norm is at most \(\delta\) when their ordinary
polydisc radius is at most \(e^{-4a_j}\delta\).

Write the exact internal stationarity equation as its Hessian-linear part
plus the terminal-linear part and all remaining Taylor coefficients.
The latter are bounded directly from the 16-per-atom budget. Define only
the numerical majorants
\[
 \widetilde B_j=e^{2a_jS}B_j,\qquad
 G_j=\frac{16N_je^{2a_jS}}{\rho_j},\qquad
 T_j=\frac{d_j+1}{\rho_j},\qquad
 Q_j=1+2M_j\widetilde B_j.
 \tag{12}
\]
The total degree-\(n\) coefficient sum of a coordinate derivative of
one atom is at most
\(16\rho_j^{-n-1}\binom{n+d_j}{d_j}\).
The inequality
\(\binom{n+d_j}{d_j}\le(d_j+1)^n\)
therefore gives, for the nonlinear gradient remainder at anchored
argument norm \(r\),
\[
 \|\text{nonlinear gradient remainder}\|
 \le G_j\,\frac{(T_jr)^2}{1-T_jr}.
 \tag{13}
\]
The terminal-linear gradient has norm at most
\(\widetilde B_j\delta\).

Take
\[
 \delta\le
 \min\left\{
 \frac1{8T_jQ_j},
 \frac1{16M_jG_jT_j^2Q_j},
 \frac{\widetilde B_j}{8G_jT_j^2},
 \frac{\rho_j}{8M_j\widetilde B_j}
 \right\}.
 \tag{14}
\]
Multiplying the exact stationarity equation by the full inverse (9)
defines a contraction on
\[
 \|w\|\le2M_j\widetilde B_j\delta.
 \tag{15}
\]
Indeed the combined internal and terminal norm is at most \(Q_j\delta\).
For \(T_jr\le1/8\), the derivative of the right-hand majorant in (13) is
at most \(4G_jT_j^2r\); after multiplying by \(M_j\), (14) makes it at
most \(1/4\). At zero internal coordinates the image has norm at most
\(5M_j\widetilde B_j\delta/4\), so the ball (15) maps strictly into itself.
All bounds apply in the complete coefficient algebra, not only pointwise.

The fixed point is consequently a holomorphic function of every terminal
coordinate, with all orders and supports retained. For real input it is
real. Its existence and the bounds are uniform in the torus volume.

## 5. It is the full compact minimum

The local fixed point must be identified with the compact minimum; local
stationarity alone would not suffice. The global real-fiber comparison in
the pinned constant-curvature proof applies to arbitrary terminal fields
of small plaquette chord, not only to its final constant-curvature example.

Here are explicit conservative budgets for its two errors, using (3).
Let
\[
\begin{split}
 C'_j&=N_jL_j^2d_j,\\
 C''_j&=N_j\left[
 \frac{384d_j^2}{\rho_j^3}
 +\frac{256L_jd_j}{\rho_j^2}
 +\frac{6144\pi d_j^2}{\rho_j^4}
 \right].
\end{split}
\tag{16}
\]
The corner comparison is a sum of
\(-2\operatorname{ReTr}[(U_{0,p}E_p^{-1}-I)(E_p-I)]\).
A word's mixed second derivative has norm at most \(L_j^2/4\) on every
real segment. If \(\|E_p-I\|\le\epsilon\), its second increment is bounded
by \(C'_j\epsilon\|w\|_2^2\).

For the shift error about a small stationary coordinate \(v\), split each
atom according to whether its local coordinate square norm is at most
\(\rho_j^2/16\). In that ball, the third-derivative Cauchy bound is
\(768/\rho_j^3\); integrating the second increment gives the first term
of \(C''_j\). Outside that ball, each real coordinate lies within
\([-3\pi,3\pi]\). The atom is globally Lipschitz with coordinate constant
at most \(8L_j\), including at a zero of its mean quaternion norm.
Its two shifted values cost at most \(16L_jd_j\|v\|_\infty\).
Its central gradient difference paired with the bounded coordinates
costs at most \(384\pi d_j^2\|v\|_\infty/\rho_j^2\).
Dividing by the local square norm, which exceeds \(\rho_j^2/16\),
gives the last two terms in (16). Incidence counting supplies \(N_j\).

These estimates prove, on the entire original compact fiber,
\[
 S(v+w)-S(v)-DS(v)w
 \ge
 [c_j-C'_j\epsilon-C''_j\|v\|_\infty]\|w\|_2^2.
 \tag{17}
\]
Every point is represented: take principal Pauli coordinates of length
at most \(2\pi\) for each relative link and subtract \(v\). The resulting
coordinates have length at most \(3\pi\) under (14).

A terminal right-coordinate bound \(\delta\) about a flat field gives
terminal plaquette chord at most \(2\sqrt3\delta\le4\delta\).
The fixed point (15) has
\(\|v\|_\infty\le2M_j\widetilde B_j\delta\).
In addition to (14), impose
\[
 \delta\le
 \frac{c_j}
 {2\bigl(4C'_j+2C''_jM_j\widetilde B_j\bigr)}.
 \tag{18}
\]
Then (17) is at least \(c_j\|w\|_2^2/2\).
The fixed point is therefore the unique global minimum in the independent
forest coordinates. Restoring their original gauge orbit gives exactly
the full compact minimum (1). This establishes the claimed
volume-uniform chart of the actual action.

## 6. Local action bound, Hessian, and exact scalar matching

Let \(\delta_j\) be the minimum of the five explicit positive quantities
in (14) and (18). On terminal coordinate radius
\(e^{-4a_j}\delta_j\), substituting the fixed point into every original
atom gives its convergent complete anchored Taylor series.
Equations (13)–(15) imply a combined argument norm at most
\(\rho_j/[8(d_j+1)]\). Summing each atom's coefficients then costs at most
\(16(1-r/\rho_j)^{-d_j}<32\).
The local joining box costs \(e^{2a_jS}\).
There are at most \(7\cdot81^j\) atoms per anchor.

To pass from an anchored norm to a rooted norm, use the uniform
translation-covariant absolute majorants constructed in Section 3 and
propagated by the coefficient fixed point. This choice is made before
taking the supremum over anchors. For each fixed translated stencil and
coefficient type, a connected support of size \(|Y|\) has at most
\(|Y|\) translated anchors placing one fixed root in it. The coefficients
at those anchors may differ at an arbitrary flat center, but all are
bounded by the same absolute majorant. Thus no translation invariance of
the actual coefficients is assumed. The inequality
\[
 |Y|e^{a_j|Y|}\le a_j^{-1}e^{2a_j|Y|}
\]
therefore gives the explicit complete rooted coefficient bound
\[
 \boxed{\displaystyle
 \|A_j\|_{\text{rooted},\,a_j,\,e^{-4a_j}\delta_j}
 \le\frac{224\cdot81^j e^{2a_jS}}{a_j}.}
 \tag{19}
\]
All supports and all winding labels remain in this bound. On a quotient
torus, repeated cells can only reduce distinct support size.

Eliminating the full quadratic history matrix in the stationary equation
gives the exact quadratic minimum. Therefore the Hessian of \(A_j\) is
the original complete repeated gauge Hessian, including every color,
alias, flat holonomy and retained block-noise contribution.
No scalar or one-axis restriction entered this proof.

Using \(A_j\) as the scalar reference removes every classical
\(g^{-2}\) mismatch on this chart, at once and without truncating its
Taylor series. The full physical density is unchanged: when replacing
\(S_j^+\) by \(A_j\), retain the exact scalar compensator
\[
 \frac{A_j-S_j^+}{g^2}
\]
in the interaction with the corresponding plus sign in the exponent.

The pinned variational theorem additionally gives, on its stated mass
domain,
\[
 \left|-g^2\log
 \frac{\rho_j(V,0,0)}
 {\bigl[(1-3^{-j})/2\bigr]^{6V_j}
  K_0^{\,4(V_1+\cdots+V_j)}}-A_j(V)\right|
 \le C V_0 g^2[1+\log(1/g)].
 \tag{20}
\]
Here \((1-3^{-j})/2\) is the original repeated contact, and
\(K_0=e^{4/g^2}/Z(4/g^2)\) retains the original normalized Haar integral
\(Z\). The imported numerical constant \(C\) is independent of depth,
volume, terminal field and mass on the stated domain. Equation (20)
covers \(0<g\le1\), \(0\le m\le1\) at arbitrary depth, including zero
mass, and \(|m|\le1/2592\) at depth one. Its exact source blob is
40339a127425271ec99f3b4e462276c3a55aefd6 at the PR #53 input above.

Equation (20) still allows a logarithmically growing error per original
fine site in the unscaled logarithm. It supplies no small rooted
prefactor, no critical signed-source normalization, and no actual
next-input source radius. Those are separate obligations.

## 7. What this resolves and what remains

The exact compact infimum is a legitimate positive nonlinear reference:
it has the inherited depth-uniform real coercivity (2), the exact full
flat Hessian, and the new complete analytic locality theorem at each
fixed depth. Thus neither a finite scalar Taylor truncation nor a
plaquette-only completion is necessary for the classical reference.

The explicit constants (6), (11), (14), (16) and (18) deteriorate with
depth. The proof does not establish a common positive chart radius or
locality exponent for all \(j\). It also makes no assertion that a
compact infimum is analytic on every rough-field chart; a general
infimum can lose differentiability when minimizing branches compete.
A depth-uniform nonlinear chart, a local bound for the full prefactor
and rough-history remainder, and the physical critical source bounds
are still needed for C15. No completion point is assigned here.

