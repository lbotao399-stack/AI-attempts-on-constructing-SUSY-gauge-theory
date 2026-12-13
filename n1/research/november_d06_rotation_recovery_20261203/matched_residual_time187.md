# R187: temporal bounds after local matching, with the true low band still present

D06 Issue #300 / PR #303, original AP/P Wilson–Majorana,
Renko6626 / native ChatGPT Astra. Parent
b8549ce12f35b496e53fb6f3646678a782c44a1b and input main
d65fb0c241e1230ee64617846ee531ca4fd7ebfd.
Applies to [the actual matched error](actual_loop_match187.md)
and the same fixed time-strip regime as R182–R183, not to the
full physical growing Hodge/Fock read.

Use a rigid \(2+1\) partition of emitter and readers, with each
strip of bounded width, held internal displacements, and the
second strip translated around the time circle. Include periodic
continuation of even total Grassmann parity. Write \(d_\tau\)
for the shorter anchor time distance, and define
\(H(\tau)=\sqrt\beta(X_\Delta-X_{\rm loop})(\tau)\) exactly by
(7) of the matching note. For every fixed \(j\ge1\) the **actual
unprojected** error satisfies
\[
 \sup_{\rm allowed}\sum_\tau (1+d_\tau)^{j-1}
                   |\Delta^j_\tau H(\tau)|\longrightarrow0.        \tag{1}
\]
There is also a projected, **undifferentiated** version: for a
shrinking true transfer log-gap cutoff \(r_*\) specified below,
project every separated centered two-interval covariance of \(H\)
above \(r_*\), leave its exact overlap collar untouched, and call
the resulting comparison \(H^{\rm high}\). Then for every real
\(0\le p<5\),
\[
 \sup_{\rm allowed}\sum_\tau (1+d_\tau)^p|H^{\rm high}(\tau)|
                                 \longrightarrow0.                  \tag{2}
\]
Each statement is an \(o(\beta^{-1/2})\) conclusion for the
corresponding matched error on its original scale. Neither
statement gives undifferentiated control of the original
discarded band. Vertices at coincident times are not treated
as independent insertions.

## 1. Rigid grouping, including the five-chord contact terms

In each triple cumulant of (7), if \(U,V\) are in one strip
and \(W\) in the other, use the exact identity
\(\kappa_P(U,V,W)=\operatorname{Cov}_P(UV,W)
-\langle U\rangle_P\operatorname{Cov}_P(V,W)
-\langle V\rangle_P\operatorname{Cov}_P(U,W)\).
The single-strip means are shift-invariant and bounded under
#528 for the scaled rosters. Those of the odd comparator are
zero. Covariances not containing the odd emitter have zero
coefficient in the free comparison if multiplied by its mean,
but to get a useful high-band bound without a rate one must
retain that mean and the reflected structure of the remaining
even groups. The two contact residual covariances already have
the required form if their differentiated reader is rigidly
co-moving with the emitter. If it moves in the opposite strip,
it cannot use the active link outside a fixed time collision
collar because its word length and time extent are bounded.
The actual contact and its signed incidence-based predictor
are then exactly zero, not a small term assigned to the wrong
strip. Inside that collar retain the exact ordered gauge
polynomials and true simultaneous contact where it occurs.
At most two bounded-width time strips therefore suffice at
every step; near overlap they lie in one wider fixed interval,
and the AP seam may be moved outside the insertion or stencil.

Both raw contact differences and actual divergence difference in
(7) have the exact chord orders from the matching note. Their
comparator leading degrees are odd 5 and 3 respectively, and
the leading \(\beta^{3/2}J_\Delta\) has odd gauge degree 3 times
a fixed finite ordered Fock bilinear. Every \(S_i\) has even
leading degree 2. A co-strip product combines the prescribed
actual gauge and Berezin polynomials before its ordered
transfer reading, so multiplying by an even scalar does not
change odd gauge parity at leading degree. The free centered
mixed comparison of all of (7) tends to zero uniformly; its
fixed separation stencils do too. The term carrying
\(\beta^{-1/2}\) in (7) is treated by bounded moments.

## 2. Unprojected time differences

Use [R182's actual two-anchor estimate](signed_temporal_variation182.md)
for each exact separated covariance. For fixed integer \(j\ge1\)
and \(a+b=L=N-2s\), once both padded gaps and all \(j\) shifted
stencils are outside a collar of width \(R\), its sum of weighted
differences is bounded by the two shifted genuine reflected
squares, by the negative-binomial sum at either signed log-gap
anchor:
\[
 \sum_{a=R}^{L-R-j} (1+\min(a,L-a))^{j-1}|\Delta^j G(a)|
 \le C_j\sum_{\zeta\in\{r,L-r\}}\sqrt{F_A(\zeta)F_{B^\dagger}(\zeta)},
 \quad r=\lfloor R/2\rfloor .
\]
This is an actual original trace assertion, not applied to
absolute values of a signed gauge measure. Lifted raw
\(d_\tau\) differs by only bounded padding on the relevant tail.
By #528 arbitrary separation comparison and uniform free
clustering the right side tends to zero in the order fixed
\(R\), \(\beta\to\infty\), then \(R\to\infty\). For terms whose
free reflection has a disconnected piece, the true centered
strip subtraction matches its free mean, as in R182.
For the bounded collision collar all stencils, including AP
wrap, retain the actual observable; fixed-roster parity in (7)
makes each tend to zero. Thus (1) follows for every fixed \(j\),
with no undifferentiated absolute-sum claim.

## 3. Six-power directed reflected bound and the high band

For a separated odd/even centered pair in (7), except the
explicitly suppressed \(T_\Delta\) term, use [#528][two] Eq. (1)
uniformly over **all** admissible separations, including their
matched actual reflected adjoints. At distance \(r_{\rm sep}\)
the free reflected square of the odd group is bounded by
\(C(1+r_{\rm sep})^{-4}\): each nonzero Gaussian expectation
of a group and its reflected copy must have at least one
crossing gauge curl bridge. There is no zero-bridge contraction
for a homogeneous odd polynomial even if it is multiplied by
even gauge scalars or an independent bounded finite Fock word.
Its actual free independent fermionic contractions, including
AP continuation, need no decay estimate here. For the centered
even gauge-only group, zero bridges cancel by its free mean and
one bridge is excluded by parity, so the corresponding free
square is \(C(1+r_{\rm sep})^{-8}\). Each bridge uses the actual
finite periodic curl kernel estimate of R181. For the even/even
covariance multiplied by an odd **single-strip mean** in the
cumulant decomposition, both squares meet the stronger
eight-power bound and the prefactor is bounded. It can be
included in the six-power conclusion. When an odd residual has
no free comparator at all the same upper bound holds.

Uniform actual two-strip comparison gives these reflected
bounds with an additive \(\eta=\eta_{N,\beta}\to0\). Centered
means and explicitly vanishing higher chords are included.
For \(u=|\log(\lambda_k/\lambda_i)|\), use the exact original
directed positive anchors of R183: weight \(\lambda_i^L/Z_N\)
when \(x=\log(\lambda_k/\lambda_i)\le0\), and
\(\lambda_k^L/Z_N\) for the other sign. For \(8/L_*\le r\le1\),
where \(L_*=N-2s_*\) is the common fixed padding lower bound,
choose distance \(\lfloor1/r\rfloor\) from the anchor.
The exponential is at least \(e^{-1}\) in the indicated
window. The two positive restricted masses are at most
\(C(r^4+\eta)\), \(C(r^8+\eta)\). Cauchy–Schwarz controls
the actual mixed directed total variation by
\[
 C\sqrt{(r^4+\eta)(r^8+\eta)}\le C(r^6+\sqrt\eta) .
\]
Both directions, and an exact diagonal counted once, are
included. The explicitly small \(T_\Delta\) term splits its
\(\beta^{-1/2}\) coefficient equally between its two bounded
strip amplitudes and contributes only an additive
\(O(\beta^{-1/2})\) to this window bound. Thus take a common
error \(\varepsilon=C(\sqrt\eta+\beta^{-1/2})\) (enlarged for
the fixed finite roster) and
\(r_*=\max\{8/L_*,\varepsilon^{1/6}\}\). No rate for \(\eta\)
is asserted.

For the directed mixed absolute measure \(\sigma\) with
\(u\ge r_*\), the exact R183 Tonelli layer identity and
finite endpoint total mass give
\(\int_{[r_*,\infty)}e^{-a u}d\sigma
 \le C (1+a)^{-6}+C\varepsilon e^{-a r_*}\)
away from the fixed collar (the atom at the inclusive cutoff
is retained). Each direction then has weighted
\(\ell^1_p\) tail \(C_p(1+R)^{p-5}
+C_p\varepsilon r_*^{-p-1}\), with the latter tending to
zero for \(p<5\). At fixed separation the cut removes at most
\(C(r_*^6+\varepsilon)\) by the window estimate, while
\(H\to0\); keep every actual overlap/coincidence in the
fixed collar. Let \(R\) grow afterwards to prove (2).
The discarded real low band can contain diagonal mass.
R184–R185 show why dropping it needs an actual matched
selection law or susceptibility estimate rather than a
tail extrapolation. None of this gives a space sum,
unprojected \(j=0\) estimate, growing read, strict all-AP,
or tuned D10 closure.

[two]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/27a1f7ceeaf530c5507ea4d5674a9faf37d64b9c/n1/research/joint65_20261211/wilson_two_interval_limit_dec12.md
