# Application of the concurrent actual-current normalization

28 November 2026. Human operator: Li Botao. Read-only scientific synthesis:
ChatGPT, GPT-6 Astra Pro, `/root/ward_mass`.

New source inspected at concurrent commit
`f3692cd2fc578b86139bd51bf7a3cdeee04b4c5c`:
`n1/research/cliff40_20261126/15/b08_actual_signal_20261128/source_norm/actual_source_relative_boundary.md`,
Git blob `581a54c6862332bd73c9f1849ca862529f1813e8`.
The exact source copy is
[concurrent_actual_source_relative_boundary.md](sources/concurrent_actual_source_relative_boundary.md).
Its cited original endpoint certificate was also inspected byte-for-byte.
Existing frozen primary proofs were not modified.

## 1. What the new source actually proves

The source's equations (1)–(3) are unconditional identities and Cauchy
inequalities on the complete physical trace. They use the actual
interacting transfer and actual strictly positive \(c_2(t)\):

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2.
\tag{1}
\]

The complete arbitrary four-step mark \(T_{\Phi_a}\) satisfies

\[
\frac{\left|\sum_a\operatorname{Tr}_{\rm physical}
 [T^{N-t-4}(TT_{\chi_a}T)^\dagger T^{t-4}T_{\Phi_a}]\right|}
 {N^3Z_Nc_2(t)}
\le
\left[
\frac{\sum_a\|T^{(t-4)/2}T_{\Phi_a}T^{(N-t-4)/2}\|_2^2}
 {N^3Z_Nc_2(t)}\right]^{1/2}.
\tag{2}
\]

The statement that the ratio on the right is at most \(1/1024\) is
explicitly a missing hypothesis in the new source. No theorem there
supplies that inequality for the original Wilson error source. The
source makes no endpoint-sign or tuning claim.

## 2. Direct application to the complete electric remainder

The full quadratic operator in equation (9) of
`complete_color_traced_remainder.md` has two transfer steps and retains
the original normalized source between the two conjugated differences.
Its original complete color and spatial contractions make it a physical
spinor mark. Its smooth kinetic kernels and finite canonical density
make it bounded at each admitted finite regulator. Thus it meets the
operator hypotheses of the new source. The individual charged factors
are kept inside this entire mark.

For the original centered mixing response, insert its complete
\(\gamma_0\)-multiple and take the four-step mark using precisely
the new source's equation (4):

\[
T_{\Phi_a}
=\frac12\left(T^2\,
 [\gamma_0\,\text{the full operator in equation (9)}]_a
-[\gamma_0\,\text{the full operator in equation (9)}]_aT^2\right).
\tag{3}
\]

This applies the original centered difference, preserves both thermal
images, and keeps the entire remainder together. No vacuum source
moment replaces its norm. The original identity or \(\gamma_0\)
matrix needed for either readout is unitary on the complete four
output positions, so both responses obey (2) with the same norm.

Consequently the concurrent theorem identifies a valid exact supplier
for our calculation: the right side of (2) for precisely (3). It gives
no numerical upper bound for that supplier.

## 3. An exact consequence involving only original propagation

The centered-difference four-step mark of the complete chi source has
the exact positive norm

\[
\begin{aligned}
&\frac1{N^3Z_N}\sum_a
\left\|T^{(t-4)/2}
\frac{T^2T_{\chi_a}-T_{\chi_a}T^2}{2}
T^{(N-t-4)/2}\right\|_2^2\\
&\qquad=
\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}4.
\end{aligned}
\tag{4}
\]

Indeed, the squared norms of its two complete terms are
\(N^3Z_Nc_2(t+2)\) and \(N^3Z_Nc_2(t-2)\). Their cross inner product
is exactly \(N^3Z_Nc_2(t)\), by cyclic factor composition. This proves
(4) without an energy truncation, a signal lower bound, or a relation
between powers of K and T.

Let \(\tau_{i,\Phi}\) mean the original i-th mixed readout of the
specific full mark (3); this labels a contribution to the unchanged
original \(\tau_i\). Equations (2)–(4) give the exact error consequence

\[
\begin{aligned}
&\frac{|(\partial_0^cc_1)\tau_{1,\Phi}
       -(\partial_0^cc_2)\tau_{2,\Phi}|}{c_2(t)^2}\\
&\quad\le
2\left[
\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}
\right]^{1/2}
\left[
\frac{\sum_a\|T^{(t-4)/2}T_{\Phi_a}T^{(N-t-4)/2}\|_2^2}
 {N^3Z_Nc_2(t)}\right]^{1/2}.
\end{aligned}
\tag{5}
\]

Each of the two original centered chi responses is bounded by Cauchy
using (4), each of the two remainder responses by (2), and the ordinary
triangle inequality gives the factor two. The numerator of (5) is a
product of separately integrated original amplitudes; its two gauge
histories remain independent. Equation (5) concerns the normalized
numerator contribution; the corresponding unnormalized contribution
is multiplied by the original \(Z_N^2\).

## 4. Why this does not close the physical estimate

Neither factor on the right of (5) is shown small by the concurrent
source. The previously available Casimir estimate still gives only
\(1200(b/\beta)^2\) for the uninserted relative kinetic difference,
and it does not bound the complete norm in (2). The source's auxiliary
thermal examples explicitly explain why relative transfer order and
positive source norm cannot supply that missing inference. They are
not Wilson counterexamples.

The new source also does not turn an original good/rough gauge
restriction into a positive event in a source probability law. Thus
the earlier conditional negative-mass gap cannot be divided by (1)
without controlling the complete signed restricted current and its
normalization. The actual propagated representation tail remains
unbounded in support; a finite bare polynomial degree does not remove
it.

For a nonzero cap mass, (2) would bound a normalized derivative error
by \(1/32\) if its source norm ratio were at most
\(\sinh^2|\log(1+m)|/1024\). This is an explicit sufficient
condition. In addition, the endpoint certificate requires all five
specified actual normalized ratios to lie within \(1/32\) of its
targets, on one common coupling family. Smallness of our quadratic
remainder alone would not prove the required leading-term comparison.

Therefore the concurrent theorem supplies a correct normalization
and the exact consequence (5), but no new estimate that establishes
the original signed endpoints, an admissible root, or the N-scaled
physical residual. The existing score and all original acceptance
quantifiers are unchanged. No new finite-check count or score credit
is assigned by this synthesis.
