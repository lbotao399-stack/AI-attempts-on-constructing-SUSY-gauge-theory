# Conditional native C15 bond marginal and finite C16 majorant

C15: on the fixed nonflat U and fixed three site tags in the bundled
fixture, enumerate the full original law on the two marked bond offsets.
Each edge's 6,561 support points reduce to three groups by identical
predictor and offset indicator; the joint 43,046,721 positive choices
reduce to nine terms. Replaying the exact quotient and the independent
marginal-slope result agrees at
37779024825514671635648/18898664525988019399376804925 for the mixed XOR jet.
This differs from trying only two selected labels per bond. The four
Lean source files are content-pinned by the fixture's source checks.
The calculation holds at fixed site tags; it does not sum over site tags,
cancel outside factors for that larger sum, integrate U, prove smoothness
across a frame cutoff, or certify a signed normalized physical denominator.
Replay with Python + mpmath in `c15_native_bond_fixture`:
`python -W error -B -m unittest -q test_two_tag_incident test_two_link_mixed test_full_bond_marginal`
(7 tests passed).

C16: for each distinct mark occurrence i, use radius r_i; coincident
ordered marks still share the source budget on their physical edge.
Weight subset coefficients by the product of their radii. If the same-law
signed denominator has nonzero scalar part and positive weighted sums
`eta_j = sum_{|S|=j} |D_S / D_0| prod_{i in S} r_i`, then the inverse's
order-k aggregate is majorized by `g_0=1, g_k=sum_{j=1}^k eta_j*g_{k-j}`.
This is the truncated disjoint-subset convolution bound. The analogous
numerator sums convolved with g bound the quotient. It extends to a
root-weighted norm only after proving compatible anchors and
submultiplicativity under union; neither is implied by the finite test.
Total eta ≤ 1/2 gives a truncated norm amplification at most 2, not
nonvanishing in a full complex neighborhood. The two-history signed
negative control uses all exact coefficients: original radii give
7073/4096 > 1; quarter radii give 352109/1048576 < 1/2. Replay from this
directory: `python3 -B c16_signed_majorant4.py`. The real C16 acceptance
still lacks physical denominator and numerator bounds in the actual mass
window and with the same conditioning; no scientific score is changed.
