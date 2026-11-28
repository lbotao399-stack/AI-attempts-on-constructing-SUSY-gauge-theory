# Complete longitudinal Ward bounds, source-weighted link tails, and mass reflection

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Coordinator: `/root`. 27 November 2026, America/Los_Angeles.
Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
task `cliff40-15`, PR
[166](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/166).
Scientific input: `1f014a7797c1b7c8b9208652b4343c710bf8ae8f`.
Original Wilson–Majorana route, theta zero.

**Three bounded results are proved. Actual tuned masses remain unproved.**
The accepted assessment stays

\[
\frac{202}{5}+0=40.40<40.45.
\]

The full physical integral at `N=36` was not evaluated. Both assessment
files, the ledger, every acceptance statement, and all earlier evidence
remain unchanged. The next unfinished tuning atom is B08.3, whose full
weight is `1/5`; none of these partial results earns a fraction of it.

## 1. The longitudinal mass shift has a complete positive bound

The [new longitudinal calculation](longitudinal/complete_longitudinal_mass_gram.md)
uses the original current coefficients and complete two-current source
map from the [original condition](longitudinal/sources/original_condition.md).
In that notation, `c_i` are the two mass-current coefficients, `tau_i`
the two centered mixing-current derivative coefficients, and `b_i` the
two complete defect coefficients. The original determinant and mass
readout obey

\[
\delta=c_1\tau_2-c_2\tau_1,\qquad
\mathfrak m-m=\frac{b_1\tau_2-b_2\tau_1}{\delta}.
\]

The full physical Gram source map \(\mathcal G\) and trace functional
\(\ell_2\) are defined in the linked source and retained without alteration.
The new bound is

\[
\begin{aligned}
|b_1\tau_2-b_2\tau_1|
\le{}&\sqrt{c_2^2-c_1^2}\\
&\times\left[
\ell_2(\mathcal G^{\partial_0^cT_0,\partial_0^cT_0})
\ell_2(\mathcal G^{B_0,B_0})
-\{\operatorname{Re}\ell_2(\mathcal G^{\partial_0^cT_0,B_0})\}^2
\right]^{1/2}.
\end{aligned}
\]

Both independent histories, the whole complex source space, every spinor
output, the cubic defect, source contacts, normalization derivatives and
thermal signs remain. The underlying real inner product retains both
coordinates of every complex entry. The proof also gives the complete
six-term first-mark Gram and the full derivative of the mass quotient.
An addition of a multiple of the centered mixing-current derivative
\(\partial_0^cT_0\) cancels; an addition
\(\mu\chi\) changes the mass readout by exactly \(\mu\).

Equations (23)–(24) of that proof specify two **unproved sufficient**
physical Gram costs. If those costs were established on the prescribed
running sequence, the exact consequences would be

\[
\delta\ge
\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2}{4}>0,
\qquad
|\mathfrak m-m|\le\frac4{20736}=\frac1{5184}
\]

at the relevant stated points, and therefore

\[
\mathfrak m(1/2592)\ge\frac1{5184},\qquad
\mathfrak m(-1/2592)\le-\frac1{5184}.
\]

The determinant bound is conditional throughout the cap; the displayed
mass-shift bound is conditional at both endpoints. These hypotheses
would give an admissible root by continuity. They are sufficient routes
and do not add new acceptance requirements. The present proof does not
establish their required smallness relative to the actual current signal.

## 2. Complete source-weighted conditional tails

The [full conditional calculation](weak_coupling/original_conditional_energy_tails.md)
keeps the original Wilson action, the complete coordinate Majorana source
vector and every original gauge link. The auxiliary law in this estimate
weights Haar measure by the norm of that entire source vector and by
\(e^{-S_W/g^2}\). It does not replace the signed physical denominator.
With every other link fixed, the exact estimate is

\[
\Pr\!\left(S_W(U)-\min_VS_W(V)\ge s
\mid\text{all other links}\right)
\le\min\!\left\{1,
21969377792e\pi^2\max\{1,12/g\}^{11}e^{-s/g^2}\right\}.
\]

The complete two-clover-current coefficient tensor has instead the bound

\[
\min\!\left\{1,
170285328588800e\pi^2\max\{1,12/g\}^{15}e^{-s/g^2}\right\}.
\]

Every higher even current coefficient is included by its actual link
degree. The norm-valued argument has no factor counting source outputs.
The stated powers use the exact quadratic expansion at the conditional
action minimum. On the original \(g_N^2=K_0/\log N\), a union bound over
all \(4N^4\) links gives the complete raw-source bound

\[
\min\!\left\{1,
87877511168e\pi^2
\max\!\left\{1,12\sqrt{\frac{\log N}{K_0}}\right\}^{11}
N^{4-s/K_0}\right\}.
\]

For fixed \(s>4K_0\), this tends to zero. This is the probability that
some link's action excess over its own conditional minimum exceeds \(s\).
It does not prove that every plaquette is small.

That distinction has an exact original-field witness. For \(6\mid N\),
the periodic field

\[
U_0(x)=e^{i\pi x_1\sigma_3/3},\qquad U_1=U_2=U_3=I
\]

satisfies

\[
S_W=2N^4,\qquad
F_{01}=-\frac{i\sqrt3}{2}\sigma_3,\qquad
\|I-\operatorname{Ad}U_{01}\|=\sqrt3,
\]

while **every link is an exact conditional action minimizer**. All four
clover leaves are included. This is an actual Wilson gauge field, not an
auxiliary thermal example. Its probability is not estimated here.

The proof additionally gives the original positive-mass Pfaffian ratio
bound \((1+2/m)^{-4}\le w_m(U)/w_m(U_0)\le(1+2/m)^4\), and a separately
stated negative-endpoint background inverse bound. Neither supplies the
missing physical source-weighted dominance or the original Ward ratios.

## 3. The exact mass reflection has different endpoints and sources

The [complete source-functional calculation](endpoints/full_source_mass_reflection.md)
keeps the entire thermal Wilson matrix and all Berezin source monomials.
On an even torus it proves

\[
Z_N(-8-m,\beta)=Z_N(m,\beta).
\]

The corresponding invertible change of the original Majorana variable is
\(\lambda(x)\mapsto i(-1)^{x_0+x_1+x_2+x_3}\lambda(x)\), with Berezin
Jacobian one. It sends the original spatially summed current to its full
\((\pi,\pi,\pi)\) current. On an odd torus it also changes the spin
boundary conditions. It therefore supplies no comparison between the
two original endpoints with the original source and thermal conditions.

The highest odd coefficient in the fully gauge-integrated difference is

\[
[m^{6N^4-1}]\{Z_N(m,\beta)-Z_N(-m,\beta)\}
=48N^4Z_{\rm gauge}\ne0,
\]

where \(Z_{\rm gauge}\) is the original pure gauge integral. At \(N=36\),
the integer factor is exactly \(80621568\). No parity of all current
ratios is inferred from this partition coefficient alone.

## 4. Verification and attribution

The primary grouped exact scientific checks are

\[
8+8+7=23.
\]

| Calculation | Author | Distinct internal AI analytic review | Primary groups |
|---|---|---|---:|
| Longitudinal mass Gram and first response | `/root/longitudinal_mass` | [Review by `/root/physical_endpoints`](longitudinal/reviews/endpoint_analytic_review.md) | 8 |
| Source-weighted conditional tails | `/root/admissible_weak_coupling`, with the three coordinator contributions attributed in the proof | [Review by `/root/longitudinal_mass`](weak_coupling/reviews/longitudinal_analytic_review.md) | 8 |
| Full source mass reflection | `/root/physical_endpoints` | [Review by `/root`](endpoints/coordinator_analytic_review.md) | 7 |

These are internal AI reviews, not human refereeing or formal proof
verification. Replayed checks, source pins, monomials within a group and
review snapshots do not add to the 23 groups. Exact algebra fixtures
retain all their declared coordinates; they do not evaluate the physical
compact integral or certify an unproved uniform current estimate.

The checked local consistency mirror matches all 66 captured files at
the scientific input. The milestone validator, coordination validator,
and all 18 coordination tests pass. These consistency tests have no
scientific acceptance effect. The final verification manifest records
the exact commands, file hashes, source provenance and review scope.

## 5. Unchanged remaining acceptance

B08.3 retains ledger status `partial` and zero credit. It still needs
actual original masses with nonzero original Ward
determinant and the prescribed scaled-mass limit on one fixed positive
running constant. The longitudinal Gram bound has no proved small cost
at the actual physical current scale. The conditional tail has no proved
source-weighted admissibility dominance, and the mass reflection leaves
the original cap and original source momentum. Their combination does
not supply an admissible root or the allowed scaled residual sequence.

B08.4 retains the compatible interacting trajectory requirement; B08.5
retains critical source identification and locality. General theta
remains unassessed. No physical spectral gap is assumed or concluded.

The concurrent electric/magnetic response packet at the input commit,
and the earlier signed-partition and auxiliary endpoint calculations,
remain intact. The [scope statement](scope/unchanged_acceptance.md)
records the exact unchanged boundary and the next quantitative supplier.
