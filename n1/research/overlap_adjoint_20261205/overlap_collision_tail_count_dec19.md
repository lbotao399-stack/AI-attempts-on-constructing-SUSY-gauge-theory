# A one-threshold physical tail count for the collision gate

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 19 December
2026, continuing PRs #641 and #644.

**Status.** The collision gate left by #641 can be split sharply into the
integrated mean count and one physical low-quartet tail count.  The new count
distinguishes exactly the two pressure-indistinguishable laws of #644 and has
an explicit threshold in the original pre-step spectrum.  This is a direct
target under the complete physical gauge law, not an interacting estimate.
No C14--C18 gate, continuum limit, ledger edit or score is claimed.

## 1. Complete physical defects

Retain the complete translated-origin endpoint top law at one fixed reduced
strength `0<u<=1`.  For every physical adjoint quartet let `v_i` be its
pre-scalar-step squared singular value and put

\[
 r_i={v_i\over u+(1-u)v_i},\qquad
 x_i=1-r_i={u(1-v_i)\over u+(1-u)v_i}.                    \tag{1}
\]

Thus `0<=x_i<=1`; `r_i` is the outgoing squared singular value and every
quartet label, charged copy and terminal image is retained.  Write

\[
 m=\sum_i x_i,\qquad c=\sum_i x_i^2,
 \qquad d(u)=E_um,
 \qquad q(u)=E_uc.                                        \tag{2}
\]

The sufficient result of #641 is `q(u)<1` with cutoff-uniform strict slack.
It gives the fixed positive least-singular-value event in the unrestricted
strength-one law in original massless-vacuum units.

For a fixed `0<=tau<1`, define the full-multiplicity physical tail count

\[
 N_\tau=\#\{i:x_i>\tau\}.                                 \tag{3}
\]

No source is changed in (3).  It is a bounded observable of the same physical
sample.  In the terminal complex spectrum the exact quartet theorem gives

\[
 N_\tau={1\over4}\operatorname {rank}
 1_{\{A_u^*A_u<1-\tau\}}.                                 \tag{4}
\]

Equivalently, directly before the scalar step,

\[
 x_i>\tau
 \quad\Longleftrightarrow\quad
 v_i<{u(1-\tau)\over u+\tau(1-u)}.                        \tag{5}
\]

Equation (5) is an exact fixed spectral window, not a soft probe.

## 2. Sharp one-threshold supplier

For every `0<=x<=1`,

\[
 x^2\le \tau x+(1-\tau)1_{\{x>\tau\}}.                   \tag{6}
\]

For `x<=tau` this is `x^2<=tau x`.  For `x>tau`, subtracting
the right side from the left gives
`(x-1)(x+1-tau)<=0`.  Equality is attained at `x=0,tau,1`, so both
coefficients in this pointwise majorant are sharp.
Summing complete quartet labels and taking one power of the actual endpoint
density gives

\[
 \boxed{\quad
 q(u)\le \tau d(u)+(1-\tau)E_uN_\tau.
 \quad}                                                     \tag{7}
\]

Together with the universal `x_i^2<=x_i`, the best of the two immediate
one-threshold bounds is

\[
 q(u)\le\min\{d(u),\ \tau d(u)+(1-\tau)E_uN_\tau\}.       \tag{7a}
\]

Consequently the direct sufficient estimate is

\[
 \boxed{\qquad
 \tau d(u)+(1-\tau)E_uN_\tau<1.
 \qquad}                                                    \tag{8}
\]

The mean `d(u)` is the first logarithmic derivative of the complete strength
polynomial.  The only extra datum in (8) is the mean number of physical
quartets below the explicit window (5).  Thus (8) combines the part pressure
does determine with precisely one tail statistic that #644 shows pressure
does not determine.

There is also an exact all-threshold identity.  With the strict count in (3),

\[
 c=2\int_0^1 tN_t\,dt,
 \qquad
 q(u)=2\int_0^1 tE_uN_t\,dt.                              \tag{9}
\]

Hence any uniform nonincreasing physical bound `E_uN_t<=B(t)` satisfying

\[
 2\int_0^1tB(t)\,dt<1                                    \tag{10}
\]

also closes the collision gate.  Formula (9) permits several disjoint
spectral windows without replacing their sum by one extensive rank.

## 3. The complete variance, including discarded means

Let `J` be the selected count of the nonnegative strength polynomial.  The
identities of #641 give

\[
 E_uJ=d(u),\qquad \operatorname {Var}_u(J)=u d'(u),
 \qquad
 q(u)=d(u)+\operatorname {Var}_u(m)-u d'(u).              \tag{11}
\]

The pointwise companion to (6) is

\[
 x(1-x)\ge(1-\tau)
 \bigl(x-1_{\{x>\tau\}}\bigr).                            \tag{12}
\]

Since `u d'(u)-Var_u(m)=E_u sum_i x_i(1-x_i)`, (12) yields

\[
 \boxed{\quad
 \operatorname {Var}_u(m)
 \le u d'(u)-(1-\tau)\bigl(d(u)-E_uN_\tau\bigr).
 \quad}                                                     \tag{13}
\]

For every physical conditioning sigma-algebra `G`, the left side is exactly

\[
 E_u\operatorname {Var}_u(m\mid G)
 +\operatorname {Var}_u(E_u[m\mid G]).                    \tag{14}
\]

Thus (13) bounds the sum of the conditional variance and the variance of the
discarded conditional mean; it does not silently remove the latter.  Inserting
(13) into (11) recovers (7).

## 4. Exact separation of the #644 obstruction

Use the two `n=8`, `u=1/3` algebraic endpoint laws of #644.  Both have

\[
 d(u)=2,\qquad u d'(u)=3/2,
\]

and the same complete strength polynomial.  Set `tau=1/4`.

In Law A every defect is exactly `x_i=1/4`, so the strict tail count is zero
and (7) gives

\[
 q_A\le {1\over4}\,2={1\over2}=q_A.                       \tag{15}
\]

In Law B every defect is zero or one, `E_uN_{1/4}=2`, and (7) gives

\[
 q_B\le {1\over4}\,2+{3\over4}\,2=2=q_B.                 \tag{16}
\]

Thus one fixed physical tail count separates the two laws sharply although
all their pressure and count data agree.  The laws remain algebraic fixtures,
not asserted gauge pushforwards.

## 5. Perturbative, chiral and obstruction tests

The split in (8) assigns two distinct jobs.  One- or two-loop running with a
bounded complete-law remainder may control the smooth bulk contribution
`tau*d(u)`.  Chiral first-variation cancellation can improve that bulk only
when it applies to the complete transported source.  The tail count in (5)
must still be bounded under the unrestricted top law; a local Taylor series
does not remove chart exits or folds.

An exact or accidental terminal kernel has `x_i=1` and is counted in
`N_tau` for every `tau<1`.  Thermal resonance and charged-sector saturation
are counted whenever they put a physical quartet below (5).  Coincident
charged labels and all image multiplicities remain separate in (3)--(5).
Common body zeros have zero endpoint-law weight.  No topology component,
charge sector, source or route is pooled.

The exponentially small discarded thermal mark of #640 is compatible with
(8), but does not bound the retained `N_tau`.  An extensive clipped-pressure
error does not control this individual low-quartet count.  To preserve the
translated `beta^(-3/50)` gain, both terms on the right of (7) must reach that
scale.  A persistent noncontact tail at fixed relative strength still needs
at least `beta^(3/50)` cyclic growth to defeat it.

The next physical target is therefore explicit: choose one fixed `u,tau` and
prove (8), or prove the integrated complete tail-count estimate (10), under the
complete unrestricted gauge law.  No conditional, finite or restricted
result here is a full interacting limit.

## 6. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_collision_tail_count_dec19.py
```

The checker verifies (1), (5)--(9), (11)--(14), equality fixtures, the #644
separation and exact total-variance retention on rational finite laws.  These
are finite algebraic checks, not an interacting gauge quadrature.

## 7. Independent review

- Technical review: OpenAI `/root/collision_tail_technical`, distinct from
  the author, verified the threshold inversion, quartet factor, both sharp
  pointwise inequalities, complete-label summation, layer-cake identity,
  strength derivative, total-variance retention, #644 fixture and the fixed
  strength-transfer reliance.  It replayed all 620,301 checks and 5,120
  additional adversarial threshold-state fixtures; final pass.
- Scope review: OpenAI `/root/collision_tail_scope`, distinct from the author,
  checked the complete physical source, original units, no probe
  substitution, unrestricted law, kernels, resonance, charged and image
  multiplicities, discarded conditional means, no pooling, nonduplication of
  open PR #600 and non-scoring status.  It required replacing an inaccurate
  ``neutral-sum'' description by ``complete tail-count'' because the count
  includes charged quartets.  The correction was applied; final pass.
