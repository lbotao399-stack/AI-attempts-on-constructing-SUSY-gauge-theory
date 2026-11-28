# Actual massive-endpoint and October supplier audit

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Researcher: ChatGPT, GPT-6 Astra Pro, `/root/tuning_rg`.
Exact project input: `47c86c54fef029f2fd68d024d02c39a605bd7459`.
Original Wilson–Majorana route; Issue 149, PR 166. New score credit: zero.

This is a precise record of attempted tuning routes. It supplies no new
physical endpoint sign or actual critical-mass existence theorem. The
source computations below identify what a massive-endpoint argument must
still prove and prevent an existing kinematic identity from being used as
that missing physical estimate.

## 1. The original October interface is scalar

I read the original `YM/RG/History.lean` at
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, Git blob
`33365810cb4e12dac569e2e3b8d5436268614c0f`. In that file:

- `Rep.eval` is the real scalar exponential of a path/activity exponent
  multiplied by a scalar activity gas.
- `History.Conv` requires its scalar `Rep.Lawful` bounds and coupling band.
- `History.Transfer` records the exact scalar push and inverse-coupling
  drift; `History.Selected` records their realized history.
- `History.partition_eq` proves the complete pure-gauge partition identity
  along such a history.

None of these declarations contains the adjoint Majorana source algebra,
the original mixed electric-current pair, or a relative massive-current
estimate. The project [October route](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cfdabc5d342474f46eaf425c24367afaa7c2d2e3/n1/research/october_recovery_20261125/ROUTE.md)
correctly states the retained-Majorana mass/current conclusions as targets
T3–T6 and W4–W7. Its Proposition P is an exact conditional body-positivity
and normalization statement. It does not identify an extracted quadratic
coordinate with the original physical Ward mass.

The existing complete Grassmann cluster theorem already transfers the
October signed cancellation and source bookkeeping at its stated input
activity budget. Its section 10 still requires that budget for the actual
normalized interacting conditional law, together with gauge dependence,
joint warning probabilities and complete source radii. Repeating the
scalar induction or its combinatorics therefore supplies no missing
actual endpoint comparison. No Lean build was executed in this audit.

## 2. The exact connected term left by bare mass recentering

Use the original same-law notation of
[complete_mass_recentering.md](sources/complete_mass_recentering.md).
At the bare first block, the actual complete coarse quadratic coefficient
is the normalized conditional average of

\[
D'(m)=3-3Q L_{\rm op}(m)^{-1}Q^\dagger,
\qquad L_{\rm op}(m)=D_W(m)+Q^\dagger Q.
\]

The positive lifted body has density
\(f_m=3^{-6V_c}\operatorname{Pf}(C_fL_{\rm op})/
\operatorname{Pf}(C_f)\), with the original gauge kernel and gauge weight
fixed in the mass derivative. Thus the complete exact derivative is

\[
\begin{aligned}
\partial_m\int\nu_{m,V}(dU)D'(m;U)
={}&3\int\nu_{m,V}(dU)Q L_{\rm op}^{-2}Q^\dagger\\
&+\frac12\int\nu_{m,V}(dU)
 D'(m;U)\operatorname{Tr}L_{\rm op}^{-1}\\
&-\frac12\left(\int\nu_{m,V}(dU)D'(m;U)\right)
 \left(\int\nu_{m,V}(dU)\operatorname{Tr}L_{\rm op}^{-1}\right).
\end{aligned}
\tag{1}
\]

Indeed, \(\partial_mL_{\rm op}=1\),
\(\partial_mD'=3QL_{\rm op}^{-2}Q^\dagger\), and
\(\partial_m\log f_m=\operatorname{Tr}L_{\rm op}^{-1}/2\).
Differentiating the original normalized quotient gives precisely all three
terms in (1). The traces retain every original spinor, color and site.
No source, contact or independent gauge integration is removed.

The established all-compact lower bound

\[
\operatorname{Re}D'(m)\ge\frac{3m}{1+m}
\]

does not supply a sign or a sufficiently small bound for the connected
second and third terms of (1). Moreover, the final physical Ward mass
includes the complete retained-field integral, rather than only this
quadratic coefficient. These are two distinct missing steps. Positivity of
the lifted body permits (1); it does not remove its connected term.

## 3. What happens to the available bare-step mass interval

The exact scalar recentering coordinate in the bare theorem is
\(3m/(1+m)\). Its formal repeated scalar composition is

\[
\underbrace{\frac{3m}{1+m}\ \text{composed with itself }j\text{ times}}_{
\text{scalar-coordinate calculation only}}
=\frac{3^j m}{1+(3^j-1)m/2}.
\tag{2}
\]

The identity follows because the reciprocal changes by
\(1/m\mapsto (1/m)/3+1/3\), so its exact iterate is
\(3^{-j}/m+(1-3^{-j})/2\).

Starting at the original negative cap endpoint gives

\[
-\frac1{2592},\quad
-\frac3{2591},\quad
-\frac9{2588},\quad
-\frac{27}{2579},\quad
-\frac{81}{2552}.
\tag{3}
\]

The second iterate lies within the proved \(1/108\) bare-step cap,
because \(9\cdot108=972<2588\). The third is outside that cap,
because \(27\cdot108=2916>2579\). The fourth exceeds even the
\(1/54\) lifted-gap scale, because \(81\cdot54=4374>2552\).

Equation (2) is not asserted to describe an interacting trajectory or the
physical Ward mass. It shows that the existing bare-step admission
constants cannot simply be iterated through the finite number of blocking
steps needed to reach a heavy terminal fermion scale. A new coarse kinetic
class or a direct terminal massive estimate must be justified before
using that strategy. Increasing the number of formal compositions is not
that justification.

## 4. A fixed small coupling constant fits conditioning, but not the old free comparison

The scope researcher `/root/tuning_scope` pointed out a useful domain
distinction. For any fixed \(K_0>0\), the original coupling
\(\beta_N=4\log N/K_0\) eventually belongs to the already proved
conditioning rectangle \([4,4N]\).

For \(N\ge16\), \(\log N\le\sqrt N\). Thus
\(N\ge K_0^{-2}\) gives \(\log N\le K_0N\), proving the upper
endpoint. Also \(N\ge3^{\lceil K_0\rceil}\) gives
\(\log N\ge\lceil K_0\rceil\log3>K_0\), proving the lower
endpoint. These are eventual domain bounds, not physical tuning bounds.

The earlier complete-current estimate in `compact_ward_root.md`, section 4,
uses

\[
u=\frac{g^2}{146279772979200},\qquad b=m+u>0.
\]

It bounds all covered original channels by an explicit multiple of
\(\exp[-d_t\log(1+b/4)]\). At the positive cap endpoint it provides
decay, without a relative determinant or mass sign. At the negative cap
endpoint its admission condition fails as soon as

\[
\log N>\frac{2592K_0}{146279772979200}.
\]

The same prior source proves loss of the unrecentered ordered determinant
comparison by a positive coupling no larger than
\(13165179568128000\log N/N\). Every fixed \(K_0/\log N\)
eventually exceeds that window. A smaller fixed \(K_0\) therefore does
not make the old free-reference comparison applicable. It leaves open a
new comparison after an actually controlled additive recentering.

## 5. The precise massive-endpoint target still missing

A complete massive-endpoint argument would need the sign of the original
Ward numerator relative to its original determinant on both endpoints,
or a strictly successful original residual witness obtained another way.
A positive fermion mass gap, an upper bound on each source coefficient, or
one nonzero marked-current matrix element alone is insufficient for this
particular two-readout quotient. In a single parity-saturated transition
all of its current readouts can be collinear; the determinant then depends
on additional transitions. The accepted finite-cutoff strict Wronskian
does not give the required relative rate for those transitions.

No actual all-volume massive negative-endpoint full-current polymer
estimate was found among the inspected source suppliers. This is a report
of the available inputs, not a theorem that such an estimate is impossible.
The next substantive supplier remains a complete relative
current/defect estimate after the actual additive recentering, including
the negative endpoint and the original signed physical normalization.

## 6. Literature boundary

Suzuki's [arXiv:1202.2598](https://arxiv.org/abs/1202.2598) proves the
chiral/SUSY tuning relation to all perturbative orders in the continuum
limit; it does not provide the uniform nonperturbative root supplier used
here. The numerical Wilson Ward determinations in
[hep-lat/0111008](https://arxiv.org/abs/hep-lat/0111008) and
[1711.05504](https://arxiv.org/abs/1711.05504) likewise do not replace a
certified original-family existence theorem. No result from those papers
is imported as such a theorem.

The source pins are recorded in `source_registry.json`. This audit adds
no primary exact-check count and no milestone completion claim.
