# Review of the Wilson subdivision and the thermal mass window

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14
and C18 at B08, D01, D02 and E07. Li Botao, human operator.
Recorded by OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
[Task and main input](wilson_subdivision_target_dec23.md)
**a0cce68cd0a721f3fb97da7d453c7a950682ce74**.

## Technical reviews

These are distinct read-only AI reviews by OpenAI Codex GPT-6
Luna within Codex. Each concerns the specified calculation with
its stated inputs. They provide neither external human refereeing
nor formal verification of upstream lemmas.

* /root/subdivision_foundations_dec23 gave a bounded **pass** at
  **79e2783a4fb7a305aac1d5b86bbc0cdbfc3b213e** for
  [Gaussian centering](wilson_subdivision_gaussian_dec23.md)
  and [squared loss](wilson_subdivision_form_dec23.md). This
  covers the tails, powers at the new scales, common-level failure
  counts, squared weights, point deletions and counting Sobolev
  pairing under the stated log variation and deletion budgets.
  The reviewer raised the union over candidate roots. The imported
  [dual estimate §3](wilson_orbit_dual_dec22.md) already charges
  at most $L^4$ roots, absorbed in $\exp(-c L^{1/3})$.
* /root/subdivision_signed_review_dec23 gave a bounded **pass** at
  **caf80a7749e20efa64a9ba4b8811688fb8d99e10** for
  [the signed comparison](wilson_subdivision_signed_dec23.md).
  Continuation to mass zero keeps the inverse margin even at
  $b=0$. The determinant and splitting costs per site have
  powers $10$ and $5$ of $\epsilon$, both greater than $40/9$.
  The reviewer checked the common failure cover, transport
  estimates, stronger tilt and the rank $r\le Ch\epsilon^{18}$
  for the point estimate, taking the local and reflected heat
  bounds as inputs.
* /root/subdivision_window_review_dec23 gave a scoped **pass** at
  the same commit for [the physical consequences](wilson_subdivision_window_dec23.md).
  The reviewer checked matching after onsite insertions, the
  neighborhood of a nonzero partition, derivative costs, spin
  comparison and independence of the two Ward integrations.
  The requested compact interval for $\beta/\log N$ and restriction
  to sufficiently large periods are now explicit in §1.
  This was the only change to the proof after this review.

## Independent acceptance and finite replay

/root/subdivision_acceptance_dec23 gave a bounded **pass** on the
full packet at **26210250f94b959f68d2e92b68af682988d6fb5f**.
The signed source theorem has the compact coupling interval.
Window (6) uses $3\mid N$, $N\ge36$, $\beta=4\log N$, $t=N/3$.
Small separate determinants and regularity on a subinterval do
not bound $N|P_t/\widehat\delta_t|$. No actual tuning witness
or compatible interacting trajectory is proved. B08.3.5 and
B08.4 stay open. C14 and C18 lack critical-domain and common
induction estimates. D01, D02 and E07 still lack the required
continuum or full physical defect statements. These five grades
remain partial. No status or scoring change is requested.

The author and the acceptance reviewer each ran the following
from this directory on the proof and
[checker](check_wilson_subdivision_dec23.py) at that commit.

~~~sh
python3 -I -B -W error check_wilson_subdivision_dec23.py
~~~

Both returned **PASS 150286 in 27 groups**. The author used Python
3.14.3 and also passed Ruff check and format check. These finite
tests include the tree and powers, 9,768 matching cases, signs and
saturation at singular matrices, and the two-history and quotient
derivatives. An initial reversed exponent test was corrected before
the recorded run. The analytic probability and uniform constants
require the written proofs.

The next physical test is a signed comparison with the original
denominator inside window (2), retaining the complete current and
both independent histories.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
