# R181 replay receipt at the original Wilson normalization

Issue #300 / PR #303, D06, Renko6626; native ChatGPT Astra,
two distinct internal research/review lanes. Parent
`73eeae02fb883e7bc3d1a98854b5335dbcbc1b81`, main
`f05edd12652ce05f09b14cd6e60ed7b399e4714e`, frozen D06
`496b64b7c802cf87e13431a8b22630ea45a352a2`.
Actual #528 patch and two-interval input blobs
`626607a1cbf3dc60934ca61aba658e8ec6a4ce16`,
`d50a387d31d5d97ee7acae78a7f1fea702ab5124`.

- Lean 4.36/mathlib project:
  `lake env lean -t0 -DwarningAsError=true /absolute/path/SignedFirstMoment181.lean`.
  Exit 0, ten algebra declarations: color bracket orthogonality,
  noncommuting face/telescope, force factor, centered contacts and
  symmetric Gaussian trace coefficient. #print axioms uses only
  propext, Classical.choice and Quot.sound in union; no sorryAx or
  additional axiom. No Haar, dyadic spectral estimates or physical
  convergence theorem formalized.
- `python3 -I -B check_face_words181.py`: 210 rational SU(2)
  closed words with exact orthogonal trace squares, and 4,908
  exact ordered rooted adjacent swaps. Exit 0.
- `python3 -I -B check_first_moment181.py`: 384 actual rooted
  weak Haar divergence jets have zero linear coefficient, with
  133 nonzero quadratic jet examples in these local bracket
  fixtures; 54 exact Gaussian third Wick cumulants including
  singular covariance; 272 exact periodic finite Fourier curl
  projection blocks including the actual zero modes. Exit 0.
  These are finite local term fixtures, not measurements of the
  signed Wilson average or nonvanishing of the entire coefficient.

Core exact Git blobs:
- `SignedFirstMoment181.lean` `d9b071c28f3537c5ab05a62168a017fb54a89d98`
- `check_face_words181.py` `d36e3da095f55922578ca574ba2d8dc891c3a856`
- `check_first_moment181.py` `e2fbea4d709e3acbe8286410238feebba1a356c7`
- `first_moment_signed_ibp181.md` `9ea1f74a22d42bda6cf06ace4915a0e1a309a6be`
- `signed_finite_read_bracket181.md` `c679174659a7072badb24b43867fada1c0314eb4`
- `summable_gaussian_roots181.md` `e4f2771ccdf72d58934d01ca6a52cfc6017c6210`

[Distinct analytic review](independent_review181.md).
Neither signs, time support, growing read nor acceptance have
been traded for auxiliary assumptions. No route, score, G or
tuned-mass status change, and no Codex.
