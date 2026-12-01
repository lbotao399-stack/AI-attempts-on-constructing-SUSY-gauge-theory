# Independent internal AI review: supersymmetric coupling response

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`determinant_curvature` agent, separately tasked from the
`physical_mass` author. 25 November 2026, America/Los_Angeles.
This is a same-model-family internal AI review, not external
human refereeing or formal verification.

## Decision and exact scope

Accept the full finite-cutoff identities (6), (7), (9)–(20)
and the full-spin thermal free calculation (22)–(27), at
their stated scopes. The combination of the original Ward
law and Berezin-Euler identity gives the explicit center
\(9V/2\), the source-degree term and the complete remaining
contacts. The signed full functional is retained.

This does not prove the required interacting bounds on the
connected defect/source insertions, the original physical
mass condition, or the complete compact one-step theorem.
The free momentum bound is not extended to a fluctuating
background. C15 and Issue 149 remain open.

## Sources independently checked

I read the original `current_and_ward.md` equations (1),
(2), (5), (9), and (15)–(22), and `positive_clover_completion.md`
equations (5)–(8), at input main
`aac65b7e7e20d09d761487254c62fb962c06301c`.
I also independently computed their Git blob hashes from the
local source bytes; they are exactly
`05529a8a27a14f7d99d927dc5f1daac5a51e85f5` and
`c89661cbb70eda6a002a46799058e9fbecacef1b`.
The actual source action, anti-Hermitian color normalization,
four based clover leaves and thermal variation are unchanged.
I also read `exact_blocking.md`, section 1, and independently
verified its Git blob `e002bf79664cbee709479407f7ae9a9728935fc1`
for the hopping-to-canonical normalization.

## Analytic review

1. In the complete matrix \(Q\chi\), the gauge velocity remains
   to the left of the second odd field. The ordinary derivative
   in the commuting spin parameter therefore contracts its
   Jacobian as \(r\gamma(XF)\lambda\), with this order.
   The coefficients are precisely \(1/(8g)\) and
   \((g/2)/(8g)=1/16\). The full Clifford trace gives
   \(-4\sum_{\rho<\sigma}(F_{\rho\sigma}^a)^2\); its
   orientation-odd matrix part was kept before taking that
   invariant trace. Equation (7)'s bosonic remainder is
   the exact inherited Wilson-minus-clover completion,
   including all four leaf multiplicities.

2. The finite Berezin-Euler identity has the sign
   \[
   \langle S_fO\rangle=-6V\langle O\rangle+
       \frac12\langle\lambda^T\partial_\lambda O\rangle .
   \]
   This follows directly from left differentiation of
   \(\lambda_i e^{-S_{\rm total}}O\), with all \(12V\)
   generators. The degree operator still returns the number
   of original gluino factors when external odd sources
   stand on the left. No inverse or pointwise positive
   Pfaffian is used.

3. Writing the fully displayed mismatch (7) as the difference
   between the gauge action, \(3S_f/4\), and the scalar
   \(Q\chi\) contraction, ordinary normalized differentiation
   gives (11). Euler cancels the disconnected fermion
   term and produces \(+3/8\) times the complete source
   degree. The Ward identity for \(\chi O\) gives
   \((Q\chi)O=\chi QO+(QS)\chi O\) under the integral.
   This verifies both contacts and their orders in (11).
   The vacuum specialization is
   \((3/4)6V=9V/2\), with both explicit defects retained.

4. \(Q\Sigma=g^{-1}\sum f\xi^TC\chi\) follows from
   \(\gamma(F)^TC=-C\gamma(F)\) and the graded product
   rule. The two necessary contractions have different signs:
   \[
   \operatorname{tr}\partial_\xi[(\xi^TCB)\chi]
      =-\chi^TCB,\qquad
   \operatorname{tr}\partial_\xi[\chi(\xi^TC\chi_y)]
      =+\chi^TC\chi_y .
   \]
   These give exactly (15)–(17), including the full
   electric/magnetic clover–gluino two-point insertion.

5. At fixed original fields, \(g=2/\sqrt\beta\) gives
   \(\beta\partial_\beta v=-v/2\),
   \(\beta\partial_\beta(Q\lambda)=Q\lambda/2\),
   \(\beta\partial_\beta(1/(8g))=1/(16g)\), and
   \(\beta\partial_\beta(g^2/4)=-g^2/4\).
   In (6), the kinetic coefficient \(1/16\) is consequently
   independent of \(\beta\), while the curvature term has
   its explicit \(g^{-2}\) response. Equation (11) substitutes
   the Ward law at fixed \(\beta\); further differentiation
   must retain these contacts, as the proof states.

6. The phase \(f=e^{i\pi x_0/N}\) is a legitimate
   antiperiodic test with
   \(\partial_0^cf=i\sin(\pi/N)f\), including the seam.
   The inequalities are coefficientwise complex moduli
   for every retained external-source coefficient. They
   do not use a positive fermion probability measure.

7. Direct linearization of all four oriented clover leaves
   gives (22). The endpoint factors carry the additional
   phase \(\pi/N\). Antisymmetry of the full Majorana
   bilinear averages the two periodic momenta
   \(p_0+\pi/N\) and \(p_0-\pi/N\), giving exactly (24).
   The remaining matrix is a real scalar plus \(i\) times
   a Hermitian Clifford vector, so its squared norm is
   the scalar square plus all four coefficient squares.
   This proves (25), and the triangle and elementary
   trigonometric inequalities give the operator-norm
   bound (26) and the physical coefficient (27), including
   its \(1/8\), mass, Wilson and thermal terms.

8. The final normalization paragraph defines \(Z_N\) as the
   canonical \(\lambda\)-variable integral, while retaining
   \(Z_{\rm hopping}=(m+4)^{-6V}Z_N\).
   Hence \(\partial_m\log Z_{\rm hopping}
   =-6V/(m+4)-\langle\Sigma\rangle\).
   The extra factor is independent of \(\beta\), so the
   coupling and mixed coupling–mass identities are unchanged.
   Each original hopping-source row retains its derivative
   divided by \(2(m+4)\); these contacts are not absorbed
   into the normalizer.

## Clarifications requested and incorporated

The author made two precise wording corrections during review:
the absolute values in (19)–(20) are applied simultaneously to
every coefficient of the retained external-source polynomial;
and the linear right side of (26) bounds the operator norm,
not the squared norm described immediately before it.
The coordinating reviewer also requested explicit separation
of the canonical and hopping partition functions. I checked
the final correction (1a) against the original blocking source,
including every hopping-source row derivative. No operator or
source term was changed.

## Independent raw-clover replay

I wrote and ran `independent_thermal_symbol_check.py` separately
from the author's verifier. It reconstructs the four oriented
leaf paths, differentiates every positive and inverse edge at
the flat background, retains the ordered endpoint bilinear,
and only then performs the full Majorana antisymmetrization.
It does not start from the proposed formula (24).

`python3 -I -B independent_thermal_symbol_check.py` exited zero:

```text
PASS: raw four-clover paths; all 81 thermal momenta; all 972 spin-color coordinates; exact Q(i,sqrt(3)) arithmetic.
```

The period-three lattice is an explicitly auxiliary exact
control. No physical mass-prescription conclusion is drawn
from that finite period.

## Independent author-verifier replay

Executed in this directory:
\[
\texttt{python3 -I -B verify\_supersymmetric\_response.py --check}.
\]
It exited zero and matched the stored certificate:

~~~text
actual_link_tangent_checks: 23328
compact_full_source_entries: 980724
thermal_momenta: 1296
euler_source_checks: 4096
odd_shift_source_checks: 16384
status: PASS
~~~

I read the complete verifier. The compact control keeps all
324 links and 972 Majorana coordinates on the period-three
torus, all 1944 clover leaves, and the entire four-by-four
spin Jacobian before tracing. Its rational quaternion
denominators and the common kinetic denominator \(1000000\)
give the coefficient \(1/16\) and the full \(3D_W/8\)
mismatch with their correct relative normalization.

The free control checks every momentum of the \(6^4\)
thermal lattice, all 5184 Clifford-vector coefficients,
and 1296 exact norm inequalities in \(\mathbb Q(\sqrt3)\).
The auxiliary twelve-generator integral checks all 4096
source monomials, including both parities, by complete
complementary Pfaffians. It does not invert a physical
background kernel or integrate over the actual interacting
gauge measure. Negative controls detect the missing
transported endpoint, a single uncancelled seam sign,
reversed odd-field order, a periodic replacement for the
Wilson spin structure, omitted Wilson scalar term, and
omitted source contacts.

The independent raw-path test above supplies a separate
derivation of the free symbol from the original clover
geometry; the author's free control checks the resulting
symbol over the larger, physical period-six grid.

## Reviewed SHA-256

| File | SHA-256 |
|---|---|
| `supersymmetric_coupling_response.md` | `c42b50ad9eb4987883323eddf53e58b69887b8ac58782d222ee17b49eceeea40` |
| `verify_supersymmetric_response.py` | `c82e396de6bb219ecc34b6601729b399a251576524720ac55544165a1fd13006` |
| `supersymmetric_response_certificate.json` | `ec50e0a4f313898014e85c91e47d9293efb2c3a2a52cfc6bdf5b9ece88028359` |
| `independent_thermal_symbol_check.py` | `a9549c364e7cf81c516b15afdea18c6e7b72aead22ae7d18ec0b25e90009ed25` |

The accepted contribution supplies explicit original-field
contacts and a controlled free kinetic mismatch. The next
analytic obligation remains an interacting common-domain
bound for those full connected insertions after actual
normalized blocking; none is inferred from this review
or from a finite certificate.

