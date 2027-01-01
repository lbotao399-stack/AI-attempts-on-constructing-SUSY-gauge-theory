# Changing the current to the four-plaquette clover

[Construction](CONSTRUCTION.md) · [Current coordinates](CURRENTS.md) · [Finite Ward identity](LATTICEWARD.md) · [Two-point test](BREAKING.md) · [Reflected pair](REFLECTED.md) · [Tree coefficient](CLOVERTREE.md) · [Verification](VERIFY.md)

The clover in this result is built from **fine links**, at the odd
site of the gluino. The external labels, $Z_n$, the variation and
the signed integral are those of the article. The extra hypothesis
for this version of the construction is a comparison of ordinary
separated **two-point** functions with one clover insertion. There
is no comparison hypothesis on their lattice differences or on
higher orders. The comparison and the estimate of the breaking
itself remain to be supplied for the physical sequence.

## Geometry and gauge invariance

For $r=\pm 1$ put $U_{+i}(x)=U_i(x)$ and
$U_{-i}(x)=U_i(x-e_i)^{-1}$. Write $P_{ri,sj}(x)$ for the product
along the path $(ri,sj,-ri,-sj)$ starting at $x$. With
$c_a(P)=\operatorname{tr}(\sigma_aP)/(2i)$ put

\[
 F^c_{ij,a}(p)=\tfrac14\sum_{r,s=\pm1}rs\,
                     c_a(P_{ri,sj}(2p+1)).
\]

[`four_loops`](ChargeLimit/CloverLoop.lean) proves equality with the
average of four positively oriented loops, all based at $2p+1$.
The positive-positive summand before averaging is exactly
`Paper.fieldStrength`. Reversal negates $c_a$ and the average is
alternating, including at periods one and two.

* [`curvature_gauge`](ChargeLimit/CloverGauge.lean) gives the adjoint
  action at the common basepoint. Contracting with the gluino in
  [`letter_invariant`](ChargeLimit/CloverLetter.lean) uses the article's
  exterior-algebra substitution and its real orthogonal adjoint.
  The proof of [smoothness](ChargeLimit/CloverSmooth.lean) extends
  the link expression to ambient matrices using star for the inverse.
* A signed permutation sends $e_i$ to $r_i e_{\pi(i)}$. On the fine torus
  the reflected coordinate is $-x_i$. The corresponding coarse coordinate
  is $-p_i-1$, as proved with modular arithmetic in
  [`Axes.odd`](ChargeLimit/CloverAxes.lean). On both tori the maps are
  [bijections and compose](ChargeLimit/CloverAction.lean).
  [`Axes.strength_pull`](ChargeLimit/CloverRotate.lean) gives
  $F^c_{ij}(R^*U,p)=r_i r_j F^c_{\pi(i)\pi(j)}(U,R_cp)$.
  [`Axes.fermion_pull`](ChargeLimit/CloverDouble.lean) checks the two-link
  product in `Paper.fermionLinks`, including reversal of the order
  in the inverse. These statements concern the geometric link variables.
  The fermion cut and the determinant do not enter this calculation.

## What changes in the finite identity

Write $X_{ij,d}(p)=\sum_a F^c_{ij,a}(p)\lambda_{p,d,a}$ and
$J(u,v)=\sum_{ijd} [u\gamma_i\gamma_j\gamma_\mu+
v\gamma_\mu\gamma_i\gamma_j]_{\alpha d}X_{ij,d}$. Both orientations
of an index pair are summed. [`CloverCurrent`](ChargeLimit/CloverCurrent.lean)
proves smoothness, gauge invariance and the pointwise formula

\[
 B_{J(u,v)}=B_{\rm paper}-
       (\beta/4)\,\operatorname{div}^{-}(J(u,v)-J_{\rm paper}).
\]

The theorem `contacts` retains every spectator contact. In particular,
the density is the same in both readings and the equality uses no
estimate on an inverse Pfaffian. This is the current substitution of
Step 25. Changing the gluino shift or averaging the two link variations
in a separate equation row is a different operation. The
[auxiliary equation theorem](EQUATIONS.md) covers that change,
including its finite contact correction and exact equality of the
ordered breaking measurements at fixed current.

## Comparing fixed profiles

For one curve $L$ take a single pair of sequences $u_n,v_n$.
For output $\alpha=0,2$, each direction $\mu$, spectator $b$ and
ordered compact smooth two-slot profile $q$, the comparison is

\[
 \begin{aligned}
 a_n^8\sum_{x,p} q(X_n(x),X_n(p))\,
    \omega_n\big(O_{n,b}(x)J_\mu(u_n,v_n)_\alpha(p)\big)
 - \sum_d E_{\mu\alpha,d}(z,y)\,
       \mathrm{latticeCorrelation}_n((b,d),q)
 \ \longrightarrow\ 0 .
 \end{aligned}
\]

Here $X_n$ in the profile is `Paper.position`, $O_{n,b}$ is the ordinary
mixed letter, and $E(z,y)$ is the [external Euclidean row](BREAKING.md).
The limit above can be checked using only a countable family of
profiles plus a uniform finite jet bound tested on that same family,
separately on each compact part of the ordered chamber.
[`sampleZero_iff`](ChargeLimit/WardZero.lean) proves both directions.
The bound is essential to the density argument.
[`Compared`](ChargeLimit/WardCompared.lean) applies it to the displayed
difference. [`Columns.transfer`](ChargeLimit/CloverColumns.lean)
also allows a common calibration of $J(s_n,0)$ and $J(0,t_n)$ to
$E(1,0)$ and $E(0,1)$. Then $u_n=z s_n$ and $v_n=y t_n$ work for
every fixed pair $(z,y)$. The coefficients may grow.

For arbitrary numbers of spectators and any insertion position,
[`measured_eq`](ChargeLimit/WardMark.lean) and
[`Calibrated.divergence`](ChargeLimit/WardCalibrate.lean) give the
following more general fact. For a tame auxiliary current, calibration
at the order and position under consideration suffices to identify the
limit of its normalized breaking there. The finite current always
multiplies on the right. The target row includes the sign for moving
it past the trailing odd letters. The proof uses
[uniform boundedness on local tests](ChargeLimit/WardEpsilon.lean),
[a scalar secant argument](ChargeLimit/WardSlide.lean) and the
[eventual absence of wraparound effects](ChargeLimit/WardPeriodic.lean).
Only fixed-profile convergence is needed, with no specified rate.

## One-sided test and the construction

Use the [same real test](BREAKING.md) with two changes. On the
breaking side use $B_{J(u_n,v_n)}$ with the full factor
$(4/\beta_n)a_n^7$. On the reflected spectator side use the
**fixed** coefficients $E(z,y)$, with the time and conjugation factors
as in [`auxSignal`](ChargeLimit/WardAuxSignal.lean). Thus there is
only one clover insertion. The quantity is allowed to have either
sign at finite cutoff.

* [`ComparePairs.test`](ChargeLimit/WardAuxiliary.lean) identifies
  recurrent smallness with sectorwise operator conservation almost
  everywhere, assuming the two-point comparison, ordinary two-point
  convergence to a Wightman average, scaling and admissibility.
* Under the bounded aggregate limit of the construction,
  [`Clover.orders`](ChargeLimit/CloverTransfer.lean) then gives the
  entire hierarchy for **external** rows tending to $E(z,y)$. It
  does not assert convergence of uncalibrated higher clover insertions.
* [`CloverTrials.construct`](ChargeLimit/CloverTarget.lean) concludes
  `Paper.SuperYangMills` under the other construction inputs and
  [one selected curve](ChargeLimit/CloverCurve.lean) satisfying this
  comparison and test. [`check_iff`](ChargeLimit/CloverTransfer.lean)
  isolates exactly the additional comparison hypothesis. The single
  bilinear actions, the nonzero variation normalization and the
  comparison with the physical currents are still necessary inputs
  of this theorem.
