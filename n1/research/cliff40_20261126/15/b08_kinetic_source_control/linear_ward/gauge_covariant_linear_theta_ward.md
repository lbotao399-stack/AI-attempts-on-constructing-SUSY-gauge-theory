# Exact cancellation of the integrated linear theta Ward source

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/linear_ward`.
Task: Issue 149, `cliff40-15`; Wilson–Majorana route; supporting evidence
for original B08.5 and the general-theta extension. Input PR 166:
`3c2b94788222790c91d29f72d5ddf5cd53e147ea`.
This is an analytic finite-regulator result and a bounded limiting corollary.
It awards no completion credit and does not identify an interacting mass.

## 1. Exact statement and the retained source family

Use the original compact Wilson action, complete oriented Majorana integral,
theta phase, supersymmetry tangent, and actual hierarchical rows. The
imported proofs and exact local bytes are listed in `source_registry.json`.
In particular, the original theta Ward term is

\[
\frac g{Z(m,\beta,\theta)}
\int dU\,d_C\lambda\,e^{-S_{\rm total}}
\left[\sum_{e,a}v_e^aX_{e,a}e^{i\theta Q(U)}\right]
O(U)\exp(\eta^TF_b(U)\lambda).
\tag{1}
\]

There may be any fixed finite number q of complete physical block rows;
`F_b` in (1) means their stacked row map, with all twelve outputs per
block. The source order is the original left-source order. For block j,
its physical side is \(R_j\) and its anchor is its original forest root.
Every fine field in each actual iterated forest, every adjoint color and
every four-spinor output remains in (1). No coarse or direct forest is
substituted for the actual row.

The additional hypothesis for the cancellation is precise: \(O(U)\) is a
bounded scalar gauge spectator that is **pointwise gauge invariant**.
Smooth invariant functions are included. For a merely bounded measurable
spectator, choose an invariant representative on the diagnostic interfaces
as well; invariance only almost everywhere with respect to volume Haar
measure does not specify the values needed by the interface measure.

**Exact result.** Every degree-one coefficient of (1) is zero. This holds
at every finite original lattice and every complex theta, wherever its
normalizing partition is nonzero. The unnormalized cancellation holds
without that nonzero-partition hypothesis. It is an identity under the
original gauge integral, including all charge interfaces.

Consequently, for these raw physical block sources and invariant scalar
spectators, the previous complete source bound also proves that the
**fully integrated** theta Ward source polynomial tends to zero with a
fixed physical supersymmetry parameter on the stated narrow mass tube and
shrinking theta disk. Sections 4–5 give the full norm and limiting regime.

The theorem does not claim cancellation of the absolute integrand norm,
of a conditional measure at fixed retained gauge field, or of an arbitrary
gauge-dependent dressed source. These distinctions matter for the original
local-output acceptance; section 6 gives exact counterchecks to the
corresponding symmetry inferences.

## 2. Gauge covariance of the entire interface distribution

For an original periodic gauge transformation \(h_x\in SU(2)\), the
changes of the actual variables are

\[
U_{x\mu}\longmapsto h_xU_{x\mu}h_{x+\mu}^{-1},\qquad
\lambda_x\longmapsto\operatorname{Ad}(h_x)\lambda_x.
\tag{2}
\]

The full Wilson action is invariant. Product Haar measure is invariant,
and the Majorana measure has Jacobian one: each real adjoint matrix is
orthogonal of determinant one and acts on all four spinors. Its determinant
on those twelve entries is \((\det\operatorname{Ad}h_x)^4=1\).
The periodic gauge transformation preserves the original temporal spin
sign. No gauge condition is imposed.

Each of the sixteen complete fundamental diagnostic matrices used by Q
is conjugated by the original sitewise fundamental gauge matrix. Its
ordered eigenvalues and its declared value on a diagnostic kernel are
unchanged. Thus \(Q(U^h)=Q(U)\) everywhere, including its declared
singular values.

The full original tangent is

\[
v_{x\mu}^a=\frac g2\left[
\lambda_x^{aT}C\gamma_\mu\xi_x+
(\operatorname{Ad}U_{x\mu})^{ab}
\lambda_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}\right].
\tag{3}
\]

Its color vector transforms at the starting endpoint by
\(\operatorname{Ad}(h_x)\); the physical test spinor is a gauge singlet.
The transported endpoint has this same transformation because
\[
\operatorname{Ad}(h_xU_{x\mu}h_{x+\mu}^{-1})
\operatorname{Ad}(h_{x+\mu})
=\operatorname{Ad}(h_x)\operatorname{Ad}(U_{x\mu}).
\tag{4}
\]
The full endpoint, four-spinor, link and color sums in (3) remain.

For a smooth test coefficient, the original derivative is defined by
\[
\int dU\,(X_{e,a}e^{i\theta Q})f
=-\int dU\,e^{i\theta Q}X_{e,a}f.
\tag{5}
\]
Changing variables (2) in this definition shows that the vector of
derivatives transforms in the same adjoint frame as the tangent. The
adjoint matrix is orthogonal, so their contracted sum in (1) is invariant
as a distribution. This is also the statement that the original
supersymmetry change of the invariant scalar phase is gauge invariant.

The accepted finite-variation theorem makes these distributions finite
measures. The distributional covariance just proved therefore extends
to bounded measurable tests with the specified interface representative.
The argument neither differentiates Q as an ordinary function nor drops
its zero-volume jump surfaces. It works for every complex theta. Fermion
integration is a finite coefficient operation and commutes with these
changes of variables, including saturated physical kernels.

## 3. The actual hierarchical row has one adjoint output

Every term of the original row is the adjoint parallel transport along
its actual hierarchical path, times its declared real normalization and
thermal sign. The fundamental transports telescope under (2), including
paths crossing the periodic cut. Thus, for the entire block row,

\[
F_{b,j}(U^h)\lambda^h
=\operatorname{Ad}(h_{\mathrm{anchor}(j)})
F_{b,j}(U)\lambda.
\tag{6}
\]

The color matrix acts as the identity on the complete four-spinor output.
Equation (6) holds equally for every blocking depth and for overlapping
blocks; it uses no relation between different paths.

Fix a degree-one source tag belonging to block j and collect its three
color coefficients while retaining its full four-spinor output. Applying
(2) only at that block's anchor, and using (3)–(6) and the invariance of O,
shows that this integrated twelve-output coefficient is fixed by
\(\operatorname{Ad}(h)\otimes I_4\) for every \(h\in SU(2)\).
If other blocks have the same anchor their unused degree-zero factors do
not change this conclusion.

In the original Pauli convention the following full adjoint identity is
exact:

\[
I_3+\operatorname{Ad}(i\sigma_1)
   +\operatorname{Ad}(i\sigma_2)
   +\operatorname{Ad}(i\sigma_3)=0_{3\times3}.
\tag{7}
\]

Sum the four change-of-variable equalities for
\(h=I_2,i\sigma_1,i\sigma_2,i\sigma_3\), with the unchanged four-spinor
identity on each. The left side is four times the original coefficient;
the right side is zero by (7). Therefore the original coefficient is
zero. No physical source coordinate has been removed: every linear
coefficient is present in the initial polynomial and has just been
evaluated exactly.

The same reasoning shows that any coefficient with exactly one raw adjoint
source at an anchor, and no other external source at that anchor, vanishes.
Only the degree-one special case is needed below. It does not assert that
every odd coefficient is zero: three adjoints admit an invariant alternating
color tensor, and the original spinor outputs remain available.

## 4. Complete physical-parameter source bound

The original theta Ward insertion contains one Majorana factor. Fermion
parity makes every even source degree, including the empty coefficient,
zero. Section 3 makes every degree-one coefficient zero. The only remaining
degrees in this **unchanged complete** finite polynomial are therefore
\(|I|=2k-1\ge3\). Here I is the original ordered source subset and
\(I_j\) contains its tags from block j.

Retain the common domain of the previous summed interface theorem:

\[
3\mid N,\quad N\ge36,\quad\beta\ge4,\qquad
-\frac1{12N^4}\le m\le\frac1{2592},\qquad
|\theta|\le\frac1{16N^4}.
\tag{8}
\]

Choose the original auxiliary cube side L, dividing the admitted periods,
so that \(p_L=L^3(3L-4)>6q+2\). This is fixed once the finite complete
physical source family is fixed. The exact physical conversion is
\(\xi_{\rm cell}=a^{-1/2}\xi_{\rm phys}\).

Apply equation (17) of the pinned summed interface proof to each remaining
coefficient. Its original normalization bounds are

\[
\left(\frac{1+|m|}{1+m}\right)^{6N^4}\le4,
\qquad
N^4|\theta|\le\frac1{16},
\qquad
e^{4N^4|\operatorname{Im}\theta|}\le\frac43.
\tag{9}
\]

Consequently every remaining coefficient has modulus at most

\[
\boxed{\begin{aligned}
&\frac{77414400}{427}\,\|O\|_\infty
\max_x\|\xi_{{\rm phys},x}\|_2
 [1024L^6(q+1)]^k
 a^{k-1}\prod_{j=1}^q R_j^{-2|I_j|}\\
&\quad\times\left[
1+M(g)^{4(L-1)L^3}
\sum_{j=1}^{6q+2}\binom{6q+2}{j}\frac{p_L}{p_L-j}
\right],\qquad |I|=2k-1\ge3,
\end{aligned}}
\tag{10}
\]
where the existing moment constant is
\[
M(g)=\frac{e\pi^2\,4^{27}49^6}{32}
\left(1+\frac{48\sqrt3}{g^2}\right)^3.
\tag{11}
\]

The numerical prefactor in (10) is exactly
\[
\frac{232243200}{427}\frac1{16}\,4\,\frac43
=\frac{77414400}{427}.
\tag{12}
\]
In particular it retains the original \(g^2\beta=4\), all four link
directions, three colors, both endpoints, the full endpoint-row completion
and the physical partition at the same angle. The physical source power
is exactly
\[
a^{|I|/2}a^{-1/2}=a^{k-1}.
\tag{13}
\]
No external source radius is decreased.

For arbitrary fixed positive original tag radii \(\rho_A\), multiply (10)
by \(\prod_{A\in I}\rho_A\) and sum over **every** subset I of the
original \(12q\) tags with odd size at least three. The empty, even and
linear coefficients have already been evaluated as zero. This gives the
complete weighted coefficient norm of the fully integrated functional
(1), with the right side exactly the finite sum of (10). The bound retains
all higher source degrees and all original coincident orderings.

## 5. Exact limiting calculation at a fixed physical parameter

Take the original physical spacing \(a=\ell/N\) and running data
\(g_N^2=K_0/\log N\), with fixed \(K_0>0\), fixed physical period \(\ell\),
fixed block sizes and fixed positive tag radii. Work on an admitted period
subsequence supporting the actual physical blocks and the fixed auxiliary
tiling. Assume the supremum of the physical test-spinor norm and that of
\(\|O\|_\infty\) are bounded along this sequence. The exact expansion is

\[
\begin{aligned}
M(g_N)^{4(L-1)L^3}
={}&\left(\frac{e\pi^2\,4^{27}49^6}{32}\right)^{4(L-1)L^3}\\
&\times\sum_{s=0}^{12(L-1)L^3}
\binom{12(L-1)L^3}{s}
\left(\frac{48\sqrt3}{K_0}\right)^s(\log N)^s.
\end{aligned}
\tag{14}
\]

For each \(k\ge2\) and integer \(s\ge1\), maximizing
\(u^s e^{-(k-1)u/2}\) over \(u\ge0\) at \(u=2s/(k-1)\) proves
\[
N^{-(k-1)}(\log N)^s
\le N^{-(k-1)/2}
\left(\frac{2s}{e(k-1)}\right)^s.
\tag{15}
\]
For \(s=0\), \(N^{-(k-1)}\le N^{-(k-1)/2}\). Substituting (14) into
(10), using \(a^{k-1}=\ell^{k-1}N^{-(k-1)}\), and applying (15) to each
of the finitely many terms proves convergence to zero. The source sum is
finite and its radii are fixed, so its complete weighted norm also tends
to zero.

This resolves the linear-degree obstruction for the fully integrated raw
block-source functional with invariant scalar spectators on (8). It does
not replace (8) by a nonzero fixed theta or by an actual critical trajectory.

## 6. What the symmetry argument cannot do

**Absolute norm and retained fields.** An adjoint-valued function can have
zero integrated vector and strictly positive integrated absolute norm.
For any nonzero real adjoint vector u, invariance gives
\[
\int_{SU(2)}\operatorname{Ad}(h)u\,dh=0,
\qquad
\int_{SU(2)}\|\operatorname{Ad}(h)u\|_2\,dh=\|u\|_2>0.
\tag{16}
\]
This is an exact symmetry example, not a Wilson configuration. It shows why
section 3 does not set the original gauge-L1 coefficient measure to zero.
If the retained coarse gauge field is fixed, changing h generally changes
that field. Conditional covariance alone does not imply its coefficient
vanishes at that fixed background. After integration over the retained
marginal, section 3 again applies whenever its hypotheses hold.

**Noninvariant spectators and covariantly dressed rows.** A second adjoint
factor can pair with the first one. For example the invariant second
moment is
\[
\int_{SU(2)}
 (\operatorname{Ad}(h)u)(\operatorname{Ad}(h)v)^T\,dh
=\frac{u^Tv}{3}I_3.
\tag{17}
\]
Its proof is rotational invariance followed by taking the trace; the
antisymmetric invariant rank-two part is zero. For \(u=v\ne0\) the
right side is nonzero. Thus inserting a noninvariant scalar coefficient
carrying an additional color factor can defeat the degree-one cancellation.

Likewise an original clover at the same anchor transforms in the adjoint.
Contracting that full clover with the one-gluino block row gives a gauge
singlet spinor source. Gauge invariance does not force its linear
coefficient to vanish. This statement is about the implication of the
symmetry, not a claim that a particular theta Ward clover coefficient is
nonzero. No clover has been set to zero in (1); it simply is not part of
the raw-row source family for which the cancellation is stated.

The previously proved bound still applies to these other sources with
their actual row budgets. In particular an unrenormalized fine physical
clover retains its previous inverse-spacing cost. A fixed-resolution
coarse clover has a fixed budget, but gauge singlet dressing alone removes
the linear cancellation and gives no new positive spacing power.

**Physical and scoring boundaries.** The reflected-mass cost on the full
signed cap remains
\( ((1+|m|)/(1+m))^{6N^4}\). No uniform critical-domain bound for that
cost, tuned Ward mass, original residual, compatible interacting
renormalization-group trajectory, full conditional activity norm or
renormalized fine-current limit is supplied here. General theta remains
unassessed; an identity for a term that is already zero at theta zero
earns no historical theta-zero credit. All original B08, C14 and C15
acceptance statements remain binding.

## 7. Verification and attribution

`verify_gauge_covariant_linear_theta_ward.py` checks the finite adjoint
identities, full four-spinor row covariance with a thermal sign, exact
source selection and scalar-dressing counterchecks, and all new rational
normalization/exponent identities. Its certificate enumerates the checks.
These finite matrix calculations do not prove the arbitrary-volume
distributional or limiting assertions; those are the analytic arguments
in sections 2–5 and the pinned prior full-source theorem.

No Lean theorem or external human review is claimed. A distinct internal
AI analytic review is to be recorded separately. The author is responsible
for this proof and its verifier; the root agent proposed investigating the
gauge-covariance cancellation and coordinates the surrounding task.
