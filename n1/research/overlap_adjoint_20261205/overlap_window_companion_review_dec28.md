# Review of spatial layers, companion filters and the conditional sharp limit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root/contact_review,
distinct same-family internal AI reviewer, 28 December 2026 UTC.
No grading, external refereeing or formal verification.

**ACCEPT within the stated research scope.** I reviewed
**94a578cffe0f456ee060d4a908332f39567529af**, tree
**ae6011db4afffee70d0c0e7ea4663c5d4f014618**, against input and
parent **a9d699ba5990393a0472c17ef89e2cf9afce93ad**.

* [Layers](overlap_window_propagation_dec28.md)
  **cd02af70072da817d614abeb02d904c243aee2be**.
* [Companion](overlap_window_companion_dec28.md)
  **d790c4bdd2a8b3dddf5de6db77164d9240a1e747**.
* [Plateau](overlap_window_plateau_dec28.md)
  **4f9e816b1e0864bc6b1a4955998ab84e919fd760**.
* [Checker](check_overlap_window_companion_dec28.py)
  **c36a417bd807de81862b490cbc4b5023c5429554**.

I verified all 20 proof pins and the imported four-sign overlap
routine **98391894a481f81b57d706c7c7bed7540609cdeb**. I use the
cited November estimates, including the shared substitution of
Proposition 118.6 and Lemma 118.7, and the pinned adjoint inputs.
The family is the fixed-order, fixed-period massless adjoint
Majorana half-overlap with all four antiperiodic signs, the original
vacuum and the undivided kernel contributions.

**Layers.** The two separated commutators produce the factor
$a^2/q^2=\alpha^{-2}$. On the large-inverse event the original
trace is controlled by the dimension and the second moment. Its
complement absorbs both omitted terms exponentially. Successive
truncations cost at most the sum of the three ranks. The three
subspace restrictions give index $3j-2$ and decay $j^{-3/2}$.
Balancing the two tails, including the rank-zero case, permits
Hölder with four separate first moments. The event split in (2)
therefore suffices for (3), also when $\alpha^2m_*\to0$.
The paper does not establish the rank hypothesis.

**Companion.** Equations (1)–(5) require no extra rank hypothesis.
The separated resolvent identity gives the $\rho^{-3}$ bound
and the omitted part has mean bounded by
$C a^{-3}\exp(-c\rho/a)$, sufficient even below a lattice step.
The first advance costs $|k|^{4+p}$ in the mean estimate. Both
signed Cayley powers and the circle profile reproduce the exact
height. The dyadic derivative bounds, Gram selection and trace
factorization justify the lower Cauchy claim with the selected
cutoff limit superior taken first. Fourier tails are uniform in
the companion scale.

The phase choice preserves the ordered determinant and uses
the stated factorization of the position profile. The opposite
line signs cancel the Pfaffian minus. The singular quartet stays
at zero. Marking atoms and varying the smooth scale logarithmically
give every fixed positive pair of sharp and smooth cuts on the
common selection. The smooth lower limit on the sharp high part
is in history variation uniformly for $b\ge b_0>0$. For the sharp
low part the added uncut reading uses fixed Borel observations.
At fixed companion the sharp lower limit uses the prescribed
geometric grids and almost every starting log height.

**Plateau.** This reduction requires (1) on every fixed separated
rectangle. The monotone clipping pairing uses the uniform second
spatial moment near the diagonal and (1) away from it. The two
separated differences give the scaled trace estimate for the
resolvent. Compact intervals of smooth thresholds and Companion's
upper bound then cover all $M\ge b_0$. The symmetric microscopic
two-sharp claim uses (5) and division by a log ratio bounded away
from zero at each distinct fixed pair. It gives no uniform estimate
as that ratio approaches one. Arbitrary ensuing lower sequences
in this reduction are taken after the cutoff limit.

I ran the following in the proof directory at the reviewed revision.

    OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_overlap_window_companion_dec28.py

All **4,395 checks in 33 groups passed**. My independent in-memory
tests also passed 240 rectangular rank budgets, 30 signed dyadic
derivative sums and 51 clipping examples. These are finite checks.
The vanishing scaled trace, equal sharp thresholds, a general
ordered pair of sharp filters and the whole retained physical
two-point family remain unresolved here.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
