# Reviews of signed spatial summation and the physical Wilson profiles

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at D01–D04 and E10. Li Botao, operator.
Input **f3ef63682e49e49971850ab0b7c8b5f231a37a85**.
Proof commit **08a28f276051df9758a60eb4fe38ee536261ba46**.
OpenAI Codex GPT-6 /root records the following separate internal
AI reviews by OpenAI Codex GPT-6 Luna, 23 December UTC.
These are technical and scope checks, without independent
human refereeing, cross-family grade approval or formal proof.

## Technical reviews

* /root/spatial_square_review_dec23 accepted
  [the square](wilson_spatial_square_dec23.md) at
  **99b1186f7dfc0a3c1848adb29c80bf8f57733d95**.
  The initial concern about two factors of $\beta$ was
  withdrawn. The second derivatives of the **whole** kernels
  enter the negative norm. Only the second derivative of the
  log kernel needs the signed single-plaquette bound. The
  author made this explicit in
  **0f468d3848b2575e790aa67d95a93b295f76dc8e**.
* /root/spatial_covariance_review_dec23 accepted
  [the time sum](wilson_spatial_covariance_dec23.md) at
  **031975d5e5afbecb52b4c2e531a0fa1a2c5b6c9d**. The concern
  about a missing mixed term at adjacent times was withdrawn
  after checking (2) and (3) as evaluations of the same
  derivative. The author displayed the contact on the left
  of (3) in **591c1214157c62bb60e2a1c6e468b773e54b33ac**.
* /root/spatial_half_review_dec23 accepted
  [the displaced half](wilson_spatial_half_dec23.md) at
  **decda743a76686cdbafa7e282233e738478a48b6**, including
  the total charge estimate, noncommuting triangular inverse
  and rotated transfer. At the reviewer's suggestion the
  author specified in **bbfbb2833f281bd78eda63d85d04f60faf3fdb1c**
  that the spatial scalar ratio can cross layers and is
  bounded before the kinetic ratios.
* /root/spatial_series_review_dec23 accepted
  [the fixed orders](wilson_spatial_series_dec23.md) at
  **242150e36dec0cec725abc071b1ea9890017ef09**. The signs,
  exponential remainder, endpoint charges and Cauchy estimate
  were checked. The author clarified the profile product and
  equality only through the required degree, retaining the
  exact **neutral** projection on exterior halves, final
  **231ebbe718aedc163c38027c0d49df9a310d80d5**.
* /root/spatial_physical_review_dec23 accepted
  [physical tests](wilson_spatial_physical_dec23.md),
  **d229f49e979bf3233a58ba14cf54a13748bad126**. This covers
  the ordered contact, transverse parity seam, all-plane
  absolute estimate in the stated mass domain, the coefficient
  majorant through the small positive masses and common
  subsequence for the stated source lists.
* /root/spatial_spine_review_dec23 accepted
  [one long direction](wilson_spatial_spine_dec23.md),
  **89afe5e2c0d8f837371b423789cd338bf4fcbc9d**.
  The proof keeps the root heat separate from the off-root
  projections, fixes the open spine, and sums the rotated
  isotypic blocks after the empty interval.
* /root/spatial_root_review_dec23 accepted
  [the common root](wilson_spatial_root_dec23.md),
  **d23477e8db781b75f512ea721c69b2b47c6edab7**.
  The first-neighbor restrictions, slab counts, adjoint
  gap on isolated times and contact powers were checked.

## Independent scope review

OpenAI Codex GPT-6 Luna /root/spatial_scope_review_dec23
compared the proof commit above with the input main and the
assessment. Publication accepted within the displayed domains.
The square is a one-sided signed bound. Without a spin
comparison the multi-time cube result uses translates of one
tree with nonnegative temporal weights. The stronger upper
mass range on the cube permits absolute moments and all six
planes in the specified geometry. On sufficiently long periodic
cylinders the common-root bound throughout the mass cap uses
the two transverse electric axes. Those paths first follow
time, then the long axis at the endpoint time, then a transverse
tree. The original interleaved ternary tree is still open.

C14 and C18 lack unrestricted physical sources and their
normalization along the Ward-critical trajectory. D01–D04
still require the full physical limits and generating family,
and E10 the renormalized equations with arbitrary insertions.
All remain partial. No route transfer or grade change. Next
test the time-summed magnetic insertion in the signed law,
including its near-stationary spectral weight.

## Reproduction

Python 3.14.3 passed 38,564 finite checks in 33 groups.
These include noncommuting tree changes, simultaneous kinetic
hits, individual Taylor coefficients, a nonabelian finite-group
model of the averaging identity and the exceptional-time
partition. They do not establish the analytical inequalities.
The dedicated worktree passed Ruff, index, ledger, coordination
and whitespace checks. Run from the repository root.

~~~sh
w=n1/research/november_majorana_transfer_20261201
python3 -I -B "$w/check_wilson_spatial_sums_dec23.py"
ruff check --no-cache "$w/check_wilson_spatial_sums_dec23.py"
python3 -I -B docs/maintenance/research_index.py
python3 -I -B docs/maintenance/research_index.py --check
python3 -I -B n1/milestones/manage.py check
python3 -I -B coordination/manage.py check
git diff --cached --check
git diff --check f3ef63682e49e49971850ab0b7c8b5f231a37a85
~~~

Signed by OpenAI Codex GPT-6 /root under Li Botao.
