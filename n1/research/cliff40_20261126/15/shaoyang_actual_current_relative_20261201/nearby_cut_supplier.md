# A nearby-cut positive comparison for the actual-current midband test

Human operator: Guo Shaoyang. Author: ChatGPT, GPT-6 Astra Pro,
`/root/second_route`. Internal AI research, not external or formal verification.
Issue #149 / `cliff40-15`; original Wilson–Majorana B08.
Inputs: PR #242 `fbf6871ce7471c00c9fff0694faa8bd5a1161cc2` and
PR #239 `890995fbbfb84c8b839ad648dcfa45799e28498f`.

**Result.** The complete magnetic derivative at the prescribed cut `t=N/3`
is bounded by `t/(t+2)` times its actual value at `s=t-1`. A positive
comparison transports the actual current mass in the *unchanged* band from
`s` to `t`. Together they give a quantitative same-mass condition directly
implying #242's `g0>b`. The supplier's physical relative value has not been
evaluated or proved small. This is a conditional analytic theorem, not a
certification of `g0>b` for the interacting law.

## 1. Same physical transfer and complete source marks

Keep `3 | N`, `N >= 36`, `|m| <= 1/2592`, `beta_N=4 log N`, the original
positive physical transfer `T`, `Z=Tr T^N`, and the entire two-step marked
columns `M_X=T_X`. Fix one admitted mass. The only operation below is changing
the separation between those same marks within the same original trace.
No operator, source coefficient, density, partition, temporal boundary,
clover term, or coupling is changed. All common momenta and four outputs
remain. In particular `M_chi=M_E+M_B` includes both exterior legs and all
contact terms, and its norm retains both ordered mixed traces.

For a separation `sigma<N/2`, write `H_sigma` for the complete paired thermal
form and `Q_sigma=(H_(sigma-1)-H_(sigma+1))/2`. On the positive-gap pair
`r>s>0`, put `u=log(r/s)` and `a_sigma=N/2-sigma`. The complete paired weights
are

\[
\begin{aligned}
w^H_\sigma(r,s)&=2(rs)^{(N-4)/2}\cosh(a_\sigma u),\\
w^Q_\sigma(r,s)&=2(rs)^{(N-4)/2}\sinh u\sinh(a_\sigma u).
\end{aligned}
\tag{1}
\]

These multiply the same full spinor contractions and the same divisor
`N^3 Z`, with every `p,r,s` retained. Equal-eigenvalue ordered pairs remain
in `H_sigma` with its original weight and contribute exactly zero to
`Q_sigma`. Equation (1) is the paired form of the existing thermal sums;
it is not a replacement of the physical measure by freely chosen weights.

For any finite list of **complete coherent-adjoint** source columns, their
real Gram matrices satisfy the corresponding matrix orders below. The
orders apply to the complete real source combinations, not individually to
an isolated ordered boundary leg whose adjoint relation is different.

## 2. Positive comparison without deleting magnetic tails

Let `s<t<N/2`, with all required neighboring cuts in the source theorem's
domain, and put `a=N/2-t`, `b=N/2-s`, so `0<a<b`.
For all `u>0`,

\[
0<\frac{\sinh(au)}{\sinh(bu)}<\frac ab.
\tag{2}
\]

One proof uses that `sinh(x)/x` is strictly increasing for positive `x`:
its derivative has numerator `x cosh x-sinh x`, whose derivative is
`x sinh x>0` and whose value at zero is zero. Multiplying (2) by the
positive complete spectral weights proves

\[
\boxed{\mathbb Q_t\preceq\frac ab\mathbb Q_s.}
\tag{3}
\]

In particular `B_t=Q_t(chi^B,chi^B) <= (a/b) B_s`.
The magnetic low tail, middle band and high tail are all included in (3).
No absolute magnetic budget has been substituted.

Fix the prescribed band `I={ell <= u <= h}`, `0<ell<h<infinity`.
The ratio `cosh(au)/cosh(bu)` is decreasing: its logarithmic derivative is
`a tanh(au)-b tanh(bu)<0`. Therefore

\[
\boxed{
\frac{\cosh(ah)}{\cosh(bh)}\mathbb H_{s,I}
\preceq\mathbb H_{t,I}
\preceq\frac{\cosh(a\ell)}{\cosh(b\ell)}\mathbb H_{s,I}.}
\tag{4}
\]

For completeness, `x coth x` is increasing since its derivative is
`(sinh(2x)-2x)/(2 sinh^2 x)>0`. Hence `sinh(au)/sinh(bu)` is decreasing and

\[
\frac{\sinh(ah)}{\sinh(bh)}\mathbb Q_{s,I}
\preceq\mathbb Q_{t,I}
\preceq\frac{\sinh(a\ell)}{\sinh(b\ell)}\mathbb Q_{s,I}.
\tag{5}
\]

To prove the matrix statements, apply each scalar inequality to the squared
norm of an arbitrary complete real linear combination of the source columns
and then sum all transitions. The original trace finiteness justifies the
full positive sums. Thus both mixed entries are retained in every Gram
matrix; (3)–(5) do not assert separate entrywise bounds on mixed traces.
The constants in (2), (4), and (5) are sharp for unconstrained nonnegative
spectral weights, by approaching zero or the corresponding band endpoint.
No sharpness for the constrained interacting Wilson source is claimed.

## 3. Direct supplier for the original target `g0>b`

Now take exactly `t=N/3` and `s=t-1`. Then `a=t/2`, `b=(t+2)/2`. In #242's
notation let

\[
k=d_t(\ell)=\sinh\ell\tanh(t\ell/2),\quad
c_2(t)=H_t(\chi,\chi),\quad
g_0=\frac{kH_{t,I}(\chi,\chi)}{c_2(t)},\quad
b_t=\frac{B_t}{c_2(t)}.
\]

If `H_(s,I)(chi,chi)>0`, (3)–(4) give exactly

\[
\boxed{
\frac{b_t}{g_0}
=\frac{B_t}{kH_{t,I}(\chi,\chi)}
\le\kappa_{t,h}\frac{B_s}{kH_{s,I}(\chi,\chi)},\qquad
\kappa_{t,h}=\frac{t}{t+2}
\frac{\cosh((t+2)h/2)}{\cosh(th/2)}.}
\tag{6}
\]

Thus the **actual same-mass** certificate

\[
\kappa_{t,h}B_s<kH_{s,I}(\chi,\chi)
\tag{7}
\]

implies the requested `g0>b_t` with the original fixed `ell,h`. For a target
margin `epsilon in (0,1)`, replace the right side of (7) by
`(1-epsilon)^2 k H_(s,I)(chi,chi)`. Then #242 gives `R/G >= epsilon` and,
on its original `P=0` set, `delta/W >= epsilon`.

The actual `c2(t)` cancels between the two normalized quantities in (6);
it has not been replaced by an absolute bound. The ordinary zero-gap mass
and both current tails remain in that denominator. Only a lower estimate
uses the designated band, while the entire magnetic derivative remains on
the left. The band has not been narrowed or chosen after the calculation.

A second form controls the direct relative norm without `k`:

\[
\frac{B_t}{G_t}
\le\frac{t}{t+2}
\frac{\sinh((t+2)h/2)}{\sinh(th/2)}
\frac{B_s}{Q_{s,I}(\chi,\chi)}.
\tag{8}
\]

Neither (7) nor a small right side of (8) is obtained from strict Gram
positivity, vacuum plaquette energy, or the absolute budget in #239. The
missing data are the *same-mass actual* `B_(t-1)` and complete current-weighted
band mass `H_(t-1,I)`, or a direct upper bound for their displayed ratio.
The advantage of (6) is an explicit positive-operator transfer from such an
anchor, with every tail and mixed contribution accounted for. It does not
claim that an anchor is easier to prove or that a mass sequence exists.

## 4. Direction of transport matters: exact negative control

Trying to use only a **longer** separation `s=t+1` reverses the safe order.
Its full magnetic multiplier is `sinh(au)/sinh((a-1)u)`, which grows like
`exp(u)`; no finite universal constant can bound `Q_t` by `Q_(t+1)`.
Here is a complete finite thermal counterexample to relative propagation
from that information alone. It is auxiliary, not a Wilson spectrum.

At `N=36`, `t=12`, use a four-state positive transfer with eigenvalues
`1,1/2,1,1/R` and parity `+,-,+,-`, `R>=2`. The full-current mark has the
Hermitian odd pair `01` of amplitude one; the magnetic mark has the odd pair
`23` of amplitude `R^5/64`. Define the electric mark as their difference.
Use all four output columns `(M,M,iM,iM)`, retaining both gamma-zero adjoint
signs. All state sums and both orientations are evaluated, with the full
`Z=Tr T^36`; no state is removed. Direct substitution into (1) gives

\[
\begin{aligned}
\rho_{13}&=\frac{(1-R^{-2})(1-R^{-10})}{3(1-2^{-10})}<1,\\
\rho_{12}&=\frac{R(1-R^{-2})(1-R^{-12})}{6(1-2^{-12})}
\longrightarrow\infty.
\end{aligned}
\tag{9}
\]

At exact `R=16`, the two ratios are
`91357271125/274877906944 < 1` and
`5842581934165/2199023255552 > 1`.
This only disproves the proposed inference from the longer-cut ratio; it
does not assign these quantities to the Wilson law or infer a physical row
sign. Full tail information or a different source comparison would be
needed in the reversed direction.

## 5. Verification and immutable sources

Actual command:

```sh
/tmp/shaoyang-susy-03-venv/bin/python -I -B /tmp/p01-second-route/verify_thermal_cut_transport.py
```

Result: PASS, SymPy 1.14.0, exact rational/Gaussian-integer arithmetic.
The five-state fixture checks both Gram matrix orders at the unchanged band
`[log 2,log 4]`, both mixed traces, ordinary zero-gap current weight and a
magnetic transition whose full-current matrix element is zero. The fixture's
supplier upper ratio in (6) is below one, and bounds its directly evaluated
target ratio. Six exact two-orientation scalar comparisons also pass. The
four-state reverse-cut control gives exactly the ratios in (9).
These fixtures test finite identities only; (2)–(8) are analytic inequalities
under the inherited actual-source hypotheses, not numerical Wilson claims.

- #242 `fbf6871ce7471c00c9fff0694faa8bd5a1161cc2`,
  `n1/research/cliff40_20261126/15/shaoyang_thermal_midband_20261201/README.md`,
  blob `f7124da916572b87c71cf675accab15ec09e03d8`: paired form, fixed-band
  quantities, and the exact original determinant implication.
- #239 `890995fbbfb84c8b839ad648dcfa45799e28498f`,
  `n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md`,
  blob `dc04d453e8816a3b6be58b3c822d54a7319eec12`: full marked source kernels,
  both original arcs, derivative Gram and unchanged normalization.

No physical endpoint sign, actual `g0>b`, tuned sequence, uniform mass
margin, B08 completion or scoring change is claimed.
