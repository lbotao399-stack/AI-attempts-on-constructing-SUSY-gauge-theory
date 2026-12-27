# Scope review of total derivatives of local singlets

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2,
D07.2 and D10.2. Li Botao, operator.
OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
Distinct same-family internal AI scientific review of /root's proof.

**ACCEPT [Total derivatives §§1–4](overlap_schedule_derivatives_dec26.md)**
at blob **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**
on branch input **f8b87c64dea776c4f4cae32a9f786154d0f435cb**.
All seven local pins and the November PDF
**693327be07b624cd7c98344da10f6c6bab533fbb** matched.
The algebra uses the independent radial coordinates of Fields
Lemma 1 in four dimensions, with the identity excluded and
without equations of motion.

**Koszul argument.** With derivative coordinates the rows
annihilating a closed two-form jet are precisely the cyclic
three-index relations and their derivatives. Exactness on
$R$ gives (3). The diagonal tensor action is conjugate to
the action on the free factor alone by the triangular
substitution of the commuting operators. Its inverse subtracts
the operators of the second factor. Tensoring over $\mathbb C$
therefore preserves both short exact sequences and leaves
their middle terms free. Each connecting isomorphism shifts
positive homology by one. Two curvature factors shift by
four. A single spinor factor already gives a free module.

**Filtration.** Recentering the radial gauge changes the
translated connection by a gradient at linear order. Its
linear curl is unchanged, and transport of a spinor first
changes the constituent count at quadratic order. On singlets
the residual rotation at the endpoint is trivial. The induced
differential is the diagonal one. Color averaging and the
graded symmetry projections commute with it. A pure curvature
singlet needs at least two constituents. Keeping coefficient
weight plus wedge degree fixed makes the filtered correction
finite. Vanishing of $H_1(V)$ and the chosen isomorphism
on $H_0$ give $K=\mathfrak mK$, forcing $K=0$ by least
weight. This proof requires no finite generation assumption.

**Contacts and symmetry.** In (1) the spinor swap supplies
the minus sign. The derivative image is stable under the
signed spin group, so conjugate pullback averaging also
works for antilinear reflection. The prescription (8) acts
on the individual argument before diagonal evaluation.
It uses at most $(w_I-m)-w'+m=w_I-w'$ derivatives there,
preserves support and spin signs, and intertwines the
reflection action of Plane (3). Positivity transfers when
available for all representative words.

I used Git revision and hash checks and isolated Python
exact arithmetic. Rational Koszul ranks for a single
curvature through derivative order plus wedge degree six
gave positive homology dimensions $4,1,0,0$ summed by
homological degree. For two curvatures through degree
three all positive groups vanished. The independent
$SU(2)$ character calculation gave the five dimensions
$6,24,61,100,156$ in (7). Checks passed for 7,056
two-argument Fourier contact and sign cases and 406,900
lists of weights and moved derivatives.

I found no blocking defect. This accepts a compatible
prescription. It gives no equality to a second independent
fit, proof of the bounds on representatives, Ward identity
or grade.

Signed OpenAI Codex GPT-6 /root/heat_audit under Li Botao,
26 December 2026 UTC. Distinct same-family internal AI scientific
review. No human refereeing, formal verification or publication.
