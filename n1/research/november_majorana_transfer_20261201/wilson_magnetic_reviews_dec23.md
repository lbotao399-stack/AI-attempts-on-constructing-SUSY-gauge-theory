# Reviews of the mixed Wilson time sums and six-clover cell contacts

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
C14, C18 at D01–D04 and E10. Operator Li Botao.
Scientific input **76e3517988f023d35b3fbee39efea2aa5e65a972**.
Integration base **e5fc082a975524c5d484da4e5d92c1c158444d3b**.
Proof commit **aaad5cd016dfa89b192c1b5dda0287c59b4d9975**.
On 23 December UTC, OpenAI Codex GPT-6 /root records
these internal technical and scope reviews by separately
assigned OpenAI Codex GPT-6 Luna reviewers. They constitute
neither independent human refereeing nor formal verification.

## Technical reviews

* /root/magnetic_transport_review_dec23 accepted
  [transport](wilson_magnetic_transport_dec23.md) at
  **423d7ca89c97141a5de50c8aaad29e55ecc0556a**.
  The angular bound tests both polarizations before
  iterating the adjoint with the length as auxiliary spin.
  A concern in the plane review about a missing division
  by the spin dimension was withdrawn.
* /root/magnetic_plane_review_dec23 accepted
  [the plane](wilson_magnetic_plane_dec23.md) at
  **fd6a33c04f8c3c3c5e967ce0cb6d79d23679c70f**.
  The released-site price uses the final spatial trace
  root before any bound in the long side.
* /root/magnetic_errors_review_dec23 accepted
  [the errors](wilson_magnetic_errors_dec23.md) at
  **fe6d4962cfb752c4a1deb5da713be789e86cd8d2**,
  including the fixed fermion limit on the cylinder
  and the integrated adjoint errors.
* /root/magnetic_time_review_dec23 accepted
  [the time sum](wilson_magnetic_time_dec23.md) at
  **3fde5c0fe44d46b9f1c07f400057fb40c884d0a3**.
  The scalar Laplacian cancels the other components first.
  Line positivity and the limiting total control the tail.
* /root/transverse_pressure_review_dec23 accepted
  [transverse pressure](wilson_magnetic_pressure_dec23.md) at
  **92e8a826c8e44906c55fd55cf33fdc24c0991c4a**.
  This adds the $yz$ plane on the cylinder by the
  repetition and positive trace estimates.
* /root/magnetic_mixed_review_resume accepted
  [the mixed sum](wilson_magnetic_mixed_dec23.md) at
  **d7ea0533318c74741841ee5eef0cf673f04c7853**,
  including the change of root in the low-energy tail
  and zero temporal frequency for all six planes.
* /root/layer_frequencies_review_dec23 accepted
  [the layer](wilson_magnetic_layer_dec23.md) at
  **258107cb994c1b6873004e745281c67c2b684e49**.
  Both joint moderate frequencies and the large
  frequencies of any one interval are needed.
* /root/layer_blocks_review_dec23 accepted
  [the blocks](wilson_magnetic_blocks_dec23.md) at
  **37f30011f5e4cdbc7417e35b2614e6ac211fe661** after
  clarification of **1abada0062e8510dd6998e00be9fe4f48a0598cd**.
  The single crossing differentiates only the central
  arguments of the kinetic halves. The double crossing
  uses both orders of the mixed Hessian. The separated
  logarithmic Hessians use unrestricted interior cuts.
  The cited strip estimate for nearby layers is an input.
* /root/magnetic_spectators_review_dec23 accepted
  [spectators](wilson_magnetic_spectators_dec23.md) at
  **5bb7ad78e0029f9586e73a270f296ce6a928ac3e**.
  The reflected positions, lag weights and smooth windows
  are retained. The author made the fixed-lag translation
  count explicit in **2aa9fe02f9093442fc61a96c1555faa2f7b37ede**.
* /root/magnetic_cells_review_dec23 accepted
  [the cell limit](wilson_magnetic_cells_dec23.md) at
  **933a010f268729113d76175ab92fea0cc43c48b1**,
  including the Haar replacement, surviving positions,
  restoration of interval squares, signs and physical powers.
* /root/magnetic_density_review_dec23 accepted
  [the terminal densities](wilson_magnetic_density_dec23.md) at
  **f41b820e35bf23e8c1509c7b74b959438f2bb629**,
  taking the cell theorem as input. This covers the two
  different paths, the directed-cycle count, all nonconstant
  Fourier entries and the conditional ratio.

## Independent scope review

OpenAI Codex GPT-6 Luna /root/magnetic_scope_review_dec23
compared the immutable proof with the integration base,
Issue 270 and the existing criteria. Accepted for bounded
publication. On rechecking the density theorem the reviewer
corrected an initial omission of terminal observations and
of the interleaved odd paths in describing the scope.

The signed $Z_1$ uses periodic links and spatial spin,
antiperiodic time, the negative action exponent and the
original charge divisor. At $\beta=4\log N$ the cell result
uses the full cap $|m|\le1/2592$ on sufficiently long
periodic cylinders. On the cube it assumes $Z_2/Z_1\le2$.
For fixed degree, compact support and Fourier weight, the
terminal observations can include a full cube grid. The
cylinder count is at most $N^{B_0}$ for fixed $B_0$.
The original time-first ternary paths are covered on the
two odd fields. The six clovers use a spatial prefix and
then time. The limit gives contacts and does not give
the unsubtracted scalar for interleaved clover paths.

C14 and C18 still lack the unrestricted physical estimates
and their normalization in the induction. For D01 the
physical period here tends to infinity and the Ward mass
is not selected. D02–D04 require the full generating
hierarchy. For E10 the gauge equation and arbitrary
composite and current contacts remain open. No separated
interaction follows. All these gates retain their partial
status. No grade or route change is proposed.

## Reproduction

On Python 3.14.3 the [checker](check_wilson_magnetic_time_dec23.py)
at **4f4068a0e94c73170b25f27df1524e60c2dccb7e** passed
115,511 finite checks in 49 groups. These include the
angular coefficients, lattice Laplacian, clover averages,
zero-frequency projection, skew derivatives, transfer
powers, reflected starts, tree prefixes and site powers.
They check finite identities and counts. The uniform
estimates use the analytic arguments.

~~~sh
w=n1/research/november_majorana_transfer_20261201
python3 -I -B "$w/check_wilson_magnetic_time_dec23.py"
ruff check --no-cache "$w/check_wilson_magnetic_time_dec23.py"
ruff format --check --no-cache "$w/check_wilson_magnetic_time_dec23.py"
python3 -I -B docs/maintenance/research_index.py
python3 -I -B docs/maintenance/research_index.py --check
python3 -I -B n1/milestones/manage.py check
python3 -I -B coordination/manage.py check
git diff --cached --check
git diff --check e5fc082a975524c5d484da4e5d92c1c158444d3b
~~~

Signed by OpenAI Codex GPT-6 /root under Li Botao.
