# Independent AI review of the complete mass response

24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating agent.
Author of the reviewed calculation: the separately tasked mass/extraction
agent. This is an AI mathematical and scope review, not external human
refereeing or formal verification.

Reviewed input: [complete_mass_response.md](complete_mass_response.md),
the original Ward identity at canonical input
a573a6a4aab8412655530317e6e4fae2dac7e617, and the exact reference
transport stated in that note. The reviewer did not author the reviewed
mass-response derivation.

## Exact checks

The complete density transport is linear and independent of the original
bare mass. Its differentiation therefore inserts the complete original
mass two-form before any transport. This is valid coefficientwise through
all Pfaffian zeros. The six full charge-form pairs give the radius-two
bound \(6\cdot2^2=24\) at each original site. Thus the displayed bound
\((24V_0)^n\|\rho_0\|\) has the correct extensive volume dependence.

For the full logarithm, the signs in the first three derivatives follow
by differentiating the complete normalized conditional functional:
\[
S'_{\rm out}=\langle S'\rangle,\qquad
S''_{\rm out}=\langle S''\rangle-\langle S';S'\rangle,
\]
\[
S'''_{\rm out}
=\langle S'''\rangle-3\langle S'';S'\rangle
 +\langle S';S';S'\rangle.
\]
The general labeled-partition formula has sign \((-1)^{k-1}\) for
\(k\) blocks. Action derivatives are even, so no additional permutation
sign is required. Applying the fixed C13 mass test after this operation
retains the contractions of all higher fermion degrees.

In the full twelve-coordinate local calculation,
\(\operatorname{Tr}(Gf)=12(121/243)\) and
\(\operatorname{Tr}[(Gf)^2]=12(121/243)^2\).
The complete scalar contribution is consequently
\[
\left(\frac{12^2}{4}-\frac{12}{2}\right)
 \left(\frac{121}{243}\right)^2
=\frac{439230}{59049}.
\]
The retained quadratic coefficient is
\[
\left(-\frac{12}{2}+1\right)
 \frac{121}{243}\frac1{243}
=-\frac{605}{59049},
\]
and the quartic coefficient is \(1/(4\cdot59049)\).
Summing all eighty-one fine sites, with the mass two-form normalized by
one half, gives precisely
\[
\frac{v}{729}\left(\frac{\chi^TC\chi}{2}\right)^2
-\frac{1210v}{729}\frac{\chi^TC\chi}{2}
+\frac{146410v}{243}.
\]
This verifies the coefficient of the first derivative at \(v=0\).
It does not set any higher power of the original interaction to zero.

The mass derivative of the original Ward defect is the displayed
\(\gamma(F^a)\lambda^a\). The normalized derivative inserts the complete
mass two-form in every current, defect and contact coefficient.
In particular the three-fermion defect yields the stated five-fermion
insertion before additional spectators are contracted.

Finally, the real-mass counterexample has effective mass
\(m-s\sin(2m/s)\), with derivative \(1-2=-1\) at zero.
Its real-mass interaction cap can be arbitrarily small, while its
complex value at \(iR\) has modulus \(s\sinh(2R/s)\).
It therefore identifies a genuine missing complex-mass or derivative
hypothesis. It is not a counterexample to the original Wilson family.

## Executed finite replay

The reviewer ran, from the task worktree,

~~~sh
python -I -B n1/research/stage45_20261124/mass/verify_complete_mass_response.py
~~~

The command exited with status zero. It verified the complete
twelve-coordinate quartic contraction and the coefficients displayed
above. Its additional finite checks covered all 81 cell sites, 80 tree
edges, 16 normalized local reflection labels, 24 Clifford reflection
identities and 5,184 full path-reflection identities. The resulting
[certificate](complete_mass_response_certificate.json) states those
finite claims explicitly. These computations do not certify an
interacting uniform estimate.

## Decision

Accept the exact density and connected-response identities, the complete
quartic-to-mass calculation, and the admitted-class transversality
counterexample within their stated scope.

The extensive bound does not prove a cutoff-uniform susceptibility.
The sign of a mixed connected response is not supplied by positivity
of the empty thermal partition. Existence of an interacting tuned
trajectory, its physical Ward condition, its source normalization and
its membership in the next input domain remain unproved here.
**B08 receives no new credit from this note.**
