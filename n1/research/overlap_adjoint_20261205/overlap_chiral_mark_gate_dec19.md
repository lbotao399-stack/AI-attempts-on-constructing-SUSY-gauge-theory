# A one-power chiral mark supplier for the collective spectral gate

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 19 December
2026, continuing merged PRs #654 and #656.

**Status.** This note replaces the determinant-weighted Weyl condition of
#656 by one scalar mean under the original massless vacuum. The reduction is
proved; the required uniform mean bound is not. No unrestricted normalization,
coupled trajectory, C14--C18 gate, ledger change or score is claimed.

## 1. Exact mark at the physical inverse-length mass

Use the untwisted quartet variables of the reflected-pressure proof,

\[
 p_m=\prod_{i=1}^{3V}\bigl[v_i+m^2(1-v_i)\bigr],
 \qquad 0\le v_i\le1,\qquad V=N^4.                    \tag{1}
\]

Every `v_i` represents one complete symplectic-chiral quartet.  With

\[
 m_N={1\over2N},\qquad
 r_i={m_N^2(1-v_i)\over v_i+m_N^2(1-v_i)},\qquad
 L_N=\sum_{i=1}^{3V}r_i,                               \tag{2}
\]

`L_N` is the actual mass-mark count evaluated as an observable under the
original law

\[
 d\mathbb P_0=Z_0^{-1}p_0\,d\mu_\beta.                \tag{3}
\]

There is no change of measure from the massless law to the massive law.  On
every field with `p_0>0`,

\[
 L_N={m_N\over2}\,\partial_m
       \log {p_m\over p_0}\bigg|_{m=m_N}.              \tag{4}
\]

Thus the observable is an auxiliary mass-response observable evaluated with
one power of the original physical law; it is not a replacement gauge law,
a terminal physical source or an expectation under `p_m`.

## 2. Direct control of the fourth trace

For `G=2N\,\mathrm{chir}\,D` and `J=(1+G^2)^{-1/2}`, quartet multiplicity
gives

\[
 \operatorname {Tr}J^4
   =4\sum_{i=1}^{3V}{1\over(1+4N^2v_i)^2}.             \tag{5}
\]

The following deterministic inequality holds for every field:

\[
 \boxed{\qquad \operatorname {Tr}J^4\le16L_N+3.\qquad} \tag{6}
\]

Indeed, if `v_i<=1/2`, then

\[
 r_i={1-v_i\over1-v_i+4N^2v_i}
 \ge {1\over2(1+4N^2v_i)},
\]

so `(1+4N^2v_i)^(-2)<=4r_i^2<=4r_i`.  If `v_i>1/2`,
sum the uniform bound `(1+4N^2v_i)^(-2)<=(1+2N^2)^(-2)` over at most
`3V` quartets.  Its contribution to (5) is at most

\[
 {12N^4\over(1+2N^2)^2}\le3.                          \tag{7}
\]

Consequently the single physical-law estimate

\[
 \boxed{\qquad
 E_0L_N\le C(1+\log N)^a
 \qquad}                                                \tag{8}
\]

implies, for every fixed `eta>0`,

\[
 \mathbb P_0\{\operatorname {Tr}J^4>N^\eta\}
 \le {16C(1+\log N)^a+3\over N^\eta}\longrightarrow0. \tag{9}
\]

This supplies the spectral global event used by #654 without a pointwise
Weyl estimate at every threshold. It still does not control an ordered
source word on the exceptional event.

## 3. Relation to the full counting function

At a general `0<m<=1/2`, let `K_m` count quartet variables with `v_i<=m^2`.
For each such variable,

\[
 {m^2(1-v_i)\over v_i+m^2(1-v_i)}
 \ge {1-m^2\over2-m^2}\ge{3\over7}.                  \tag{10}
\]

Hence the complete complex-slot count at `t=2Nm` obeys

\[
 \mathcal N_G(t)=4K_m
 \le {28\over3}\sum_i{m^2(1-v_i)\over
                              v_i+m^2(1-v_i)}.          \tag{11}
\]

Equation (11) is a second exact interface to a scale-dependent chiral mark.
Unlike #656, (6) needs only the single physical value `m_N=1/(2N)`.

## 4. Why present pressure control does not close (8)

Pointwise,

\[
 r_i\le\log\left(1+{m_N^2(1-v_i)\over v_i}\right),
\]

and therefore

\[
 E_0L_N\le E_0\log{p_{m_N}\over p_0}
 \le\log{Z_{m_N}\over Z_0}.                            \tag{12}
\]

The last step is Jensen.  The existing clipped-pressure estimate is
extensive; even its `CVm_N^2` term is `CN^2`.  It therefore does not imply
(8), exactly as an extensive pressure error cannot control one low quartet.
No derivative of that pressure bound is taken here.

The new analytic target is the one-power quenched mark (8).  A chiral or
one-/two-loop route would have to prove the bare-to-physical scaling with a
uniform remainder under the complete interacting law, including the
variance of discarded conditional means.  A perturbative coefficient or a
classical dimension alone is insufficient.  On a matched trajectory this
is the precise place where a chiral renormalization or anomaly identity with
a uniform remainder could be used before blocking.

Thermal resonance, accidental near-kernels and the charge-sector
degeneracies of the base overlap operator are retained because (1) runs over
every base quartet. Exact kernels are vacuum-null for (3). Terminal image
multiplicities and saturated source sectors that cancel those zeros remain
open. The collar eighth moment, separated window, charged two-plane test and
exceptional-set source integrability also remain open. No topology component,
source, charge sector or route is pooled. Open PRs #600 and #603 are
untouched.

Unlike PR #600's conditional local `W2` spectral-averaging route, this result
uses no Wegner hypothesis and proves only a deterministic reduction from the
#654 fourth-trace event to one mass-mark mean.

## 5. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_chiral_mark_gate_dec19.py
```

The checker verifies (4)--(7), the general threshold constant in (10)--(11),
and the logarithmic comparison in (12). These are finite algebraic checks,
not an interacting gauge quadrature or a proof of (8).
