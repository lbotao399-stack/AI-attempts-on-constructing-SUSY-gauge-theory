# Independent mathematical source review: Wilson weight and exact finite Ward identity

Reviewed exact author head `2603cc8b7a757f27118fbbbbd5e80cfdeaec6724`, by OpenAI Dot, 30 December 2026. Review is of the mathematical statements and exact source, not a new independent kernel build.

## R1 Step 06: ACCEPT updated form

The already reviewed gauge-covariant block gauge/gluino maps, pushforward measure, iterated observable pullback, invariance, and independent Gaussian source average are unchanged. The new statement constructs the actual Wilson family rather than postulating a `Weight` of the desired density. The literal ordered four fine-face loop decomposition gives the bound four times the cutoff chord; conjugation and inversion preserve its norm. The adjoint chord enlarges it by at most two, providing regularity on the nonzero support. The finite Wilson product is continuous, nonnegative, gauge invariant and positive at the trivial field from the class cutoff and positivity at one. Thus `wilsonFamily` satisfies exactly the existing Weight inputs, and the old lattice value equality applies with definitional density equality. This supplies the newly added assertion without changing the observed physical source. The native later RG trajectory and its quantitative estimates remain distinct steps.

## R1 Step 24: ACCEPT finite named theorem

The actual target doubled gauge links are varied along the one-parameter SU(2) left-translation at the first constituent of each fermion link. The same subgroup action converts the derivative at zero into the derivative at arbitrary parameter; the bounded scalar derivative and compact Haar measure justify differentiation of the invariant integral. The smooth observable and C1 cutoff are genuine finite-lattice assumptions; in the vanishing cutoff branch, nonnegativity makes its derivative zero and the bounded masked Gaussian provides the little-o product, without dividing by a vanishing weight or differentiating an off-support sign operator. On nonzero support, the link remains regular locally, and the derivative of the overlap action is exactly the stated form.

The Grassmann derivative is a right odd derivation; the Berezin integral of a derivative vanishes, and the even Gaussian form is central. This gives the full unnormalized finite integral identity for the actual response. Splitting response into the specified backward divergence of the lattice current and the explicit residual X gives the asserted finite Ward identity. No assumption of finite-cutoff supersymmetry is used.

The graded product rule, separation of odd fine-site anchors/first-link turns, and the finite Clifford identity give exactly the far-contact vanishing and same-site bilinear variation in Step24. Smooth local representatives and a smooth trace cutoff exist. These are the full finite named assertion of Step24. The residual X is explicitly defined from the variation and current, and no estimate of its renormalized continuum limit (Step25) is asserted.

Source pins:

- `formal/overlay/Paper/Wilson.lean` Git blob `5b4a1e3fedb8b4f3d8d840cf507c303cb0fef9f0`
- `formal/overlay/Paper/Step06.lean` Git blob `37484cdae540b50d7f1fd8ce1894db2bacf0b2e8`
- `formal/overlay/Paper/Step24.lean` Git blob `c9dc14dc065288e1b3573a23131a779b08e11ddd`
- `formal/overlay/Paper/Variation.lean` Git blob `1dc851a0d8b669a6b60d613452dd8e99ea1b3365`
- `formal/overlay/Paper/Supervariation.lean` Git blob `bedc1f9088c10f3cb4542be74f5426bd31ad1f14`
- `formal/overlay/Paper/Vary.lean` Git blob `bbfae792b8d5a49e42c4aefce434b1a55a7ed011`
- `formal/overlay/Paper/Slope.lean` Git blob `d904f30881218b0934de44d39169b9b03be2abe3`
- `formal/overlay/Paper/Smooth.lean` Git blob `cf242247042a26b45ef901bc3a1e821e21e6e08e`

Author receipt lists Paper.step06 and Paper.step24 with only the three ordinary axioms. Root independently replayed the frozen score checker on this exact author head (37.87, T7), not the full native Lean kernel closure. The separate exact baseline replay is in progress.
