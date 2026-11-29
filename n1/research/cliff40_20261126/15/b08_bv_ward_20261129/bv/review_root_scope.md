# Independent internal analytic review of trajectory and contact scope

Reviewer: ChatGPT, GPT-6 Astra Pro, separate agent `/root/bv_match_36`.
Author reviewed: `/root`. Date: 29 November 2026.
This is an internal AI analytic review, not external peer review or a
formal proof certificate. The reviewed bytes are bound below.

| File within this packet | SHA-256 |
|---|---|
| `trajectory/matched_defect_and_physical_mass.md` | `544194c27b05078058a1791a3c356080c6175de39a789a381d56870c763b4760` |
| `inputs/legacy_bv_scope_audit.md` | `926d6f7c695c5cd2b50ae2cc0a1500ff1d85319ebd829aad603bdc5fbf60cc8d` |
| `crosscheck/independent_contact_crosscheck.md` | `2bd36ba64348ffd9d799e0818ef8325c92717bb26e42ae587ab8af100da8bd27` |
| `crosscheck/pr220_joint_density_contact_ward.md` | `94ad6da7f1ca0ed4fb654f978c5fa43190e0c05cc766e1b13736f8775bc27fde` |

## Calculation reviewed

The left-source coefficient has the required sign:

\[
[\eta]\,\Delta e^{-S_{\rm total}+\eta\chi+H_\xi}\big|_{*=0}
=e^{-S_{\rm total}}[(Q_\xi S_{\rm total})\chi-Q_\xi\chi].
\]

The original local variation contributes the exact factor \(1/g\).
After the original cut support is imposed and the two original readouts
are applied, the coefficient is \((s_i+b_i+mc_i)/g\); multiplying by
the same nonzero bare \(g\) yields the original Ward equation. The
probe contact is zero by the original clover support, not by omitting
its variation before differentiation.

I independently substituted \(\widehat s_i=-\widehat b_i-m\widehat c_i\):

\[
\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2
=\widehat b_1\widehat\tau_2-\widehat b_2\widehat\tau_1
 +m(\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1).
\]

Thus the matched Stokes identity leaves the original mass ratio
unchanged. Each product retains its two independent complete histories;
the squared residual needs four. No physical determinant exclusion or
signed integrated center follows from this algebra.

The legacy scope audit correctly distinguishes the copied periodic
vacuum-germ and native four-corner constructions from the global thermal
Wilson measure. Its first-ghost obstruction is explicitly limited to
the pilot in which \(\xi\) is external and the Laplacian pairs the
original physical fields only. Under that restriction, higher ghost
degree and physical antifield degree cannot cancel the zero-antifield
first-ghost Wilson defect. A larger ghost sector could add divergence
data, and the audit explicitly leaves that possibility to a new matched
construction. It does not assert an unrestricted impossibility theorem.

For the PR 220 contact cross-check I checked the copied original
equations (6), (8)–(9), the original Wilson temporal split, and the
separated Berezin equation. The density contact reduces to

\[
\lambda-\tfrac12[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger]\lambda,
\]

and the retained boundary-source row supplies precisely the omitted
temporal-neighbor term. Their sum is the full original source. The
density link derivative has the negative insertion
\(-\lambda^TC(XD_W)\lambda/2\). Its pairing with the opposite original
current therefore retains the full four-gluino family and the ordered
sign. This verifies the contact convention without importing a PR 220
bound or changing its branch.

## Verdict

The reviewed finite identities and scope statements pass. The reviewed
files make no claim of an evaluated original \(N=36\) gauge integral,
of exact finite QME closure, or of an admissible asymptotic tuned family.
They provide no new acceptance credit; the reviewed score stays 40.44.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/bv_match_36`.
