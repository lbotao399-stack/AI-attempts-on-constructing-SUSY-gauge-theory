# Step19(a)–20 actual compact positive-halfword momentum domain

Task issue #1655, owner formalization PR #1639, adjoint-overlap.
Human operator Renko6626 and native Dot subagent; independently
reviewed previous locks, no Codex, no remote writes, no score changes.
Extends the literal previously realized H and four spacetime momenta
on the *same* canonical OS Hilbert, not a second spectral model.

## Exact source and nonduplication

- Owner #1639 80c3aceb7149061e117278363512257c700404e8:
  paper/main.tex a88ed9090e9757a8e5d05ee6405417ee1d4ccc6a,
  claims.json 18b3e8c1fb832c7187944ed662f9f137862351e3,
  STATUS.md 0b7cdd164e900f3dd4a3ddb969cdec4847999795
  (43.87/100 at this exact pin, 8/30 proved steps; Step19 remains open).
  Steps19(a)/20 and original Operators graph-domain requirement.
  Owner Ward proof files unchanged from b28074f4:
  README.md 2b9b1c37bda496f88ed336b11f6a8e62aadace43,
  SmearedWard.lean 9c4858e78302f2e8c9d61f85628e8adbd2d2f714,
  WickBridge.lean a9b0947d724b220ecafd6d6e89f8f33d06449d8e.
  They do not construct the same OS compact profile derivative domain.
- Main 2e325b417dc0ca6f56edf94f385a1dd475cb23a4, original
  n1/research/overlap_adjoint_20261205/overlap_forward_cone_dec26.md
  d62c681a43badce702f3eccd0bf1cf00f0b3b70a. Actual source
  derivative identities and original U05/Operators graph argument;
  mass_gap_u05_actual_forward_cone_dec29/THIN_WARD_SOURCE.md
  281d0e02b4fc24ba511461eba6619b8f7912c4a7,
  prior scalar/abstract donor graph proofs credited in
  ../step19-heat-word-core/README.md. The new contribution here is
  the strong **Schwartz and Hilbert norm difference quotient**,
  exact *physical* fixed-label linearity and compact test support,
  and actual momentum action on the same plant vectors. The
  separate point-word/whole-spectral smoothness of that donor
  is not borrowed as a premise or claimed proved.
- Reuses earlier adopted #2107/#2091 exact actual joint Schwartz
  hierarchy, physical label reflection, actual tensor, full
  Schwartz Gram continuity, weighted Schwartz translation bound,
  compact plant density/energy graph core, same-H real-time group
  and exact literal P(d) graph. Previous exact dependency manifests
  checked by replay. All results use the same G of
  halfGram S actualJointTensor R 3 u, with existing original source
  and OS translation-flow requirements. Within-half collisions
  and empty words remain allowed; no finite-product-only or
  pairwise-distinct-coordinate restriction.
- Lean4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
  Ten unmodified Mathlib leaves for SchwartzSpace.Deriv and
  FDeriv.Symmetric were absent from the existing sparse cache.
  Exact dependency closure and source hashes recorded in deps.txt
  and MATHLIB_SHA256SUMS (plus prior spectral overlay).
  All compiled with --trust=0 -DwarningAsError=true; no global
  source updates or Mathlib umbrella rebuild. No library source
  or olean included in the packet.

## Five new modules

1. **SchwartzDirectionalShift**. For arbitrary Schwartz f on a real
   normed vector space and a fixed direction v, its genuine
   directional derivative is Mathlib's ∂_v f. Mixed partial
   equality follows smooth Hessian symmetry and iterated
   line-derivative induction, hence
     D^n(∂_v f)(x) = (D[D^n f](x)) v.
   Apply prior exact weighted first-difference estimate to ∂_v f;
   for every weighted seminorm p_(r,n), a constant C depending
   only on f,v,r,n bounds the remainder:
     p_(r,n)(f(·−tv) − f + t∂_v f) ≤ C |t|²
   whenever |t|‖v‖≤1. Proof uses a real-segment mean value bound
   on the weighted n-th derivative remainder, not pointwise
   calculus substituted for a norm estimate. Therefore
     (f(·−tv)−f)/t → −∂_v f
   in full Schwartz topology at t→0, t≠0. No uniform
   differentiability of the bounded translation operators in
   operator norm is asserted.
2. **HalfProfilePlant**. Fix the actual label list a and number of
   insertions. Strict-half Schwartz profiles form a complex
   submodule since support of sum is inside union and scalar
   multiplication cannot enlarge support. The actual halfGram
   is linear in its second profile (tensor formula and common
   hierarchy CLM), conjugate in the first via the exact Hilbert
   inner product. Prior OS-null relation lemma thus descends
   additivity and complex linearity to plant vectors. Strong
   continuity of the resulting fixed-label profile→G.H CLM
   follows from the four Gram entries and squared Hilbert norm
   of their difference, using full Schwartz convergence. This
   explicitly avoids the false inference of norm differentiability
   from weak row differentiability.
3. **CompactWordMomentum**. Total direction is the literal
   simultaneous displacement of all point slots, and its
   derivative is the finite sum over individual slots:
     ∂_(d,...,d)f = Σ_j ∂_(single j d)f.
   Actual differentiation cannot enlarge topological support,
   hence preserves strict half and compactness. Apply the CLM
   in (2) to the full Schwartz slope limit in (1). Tangent v
   gives two-sided strong derivative of the actual translation
   orbit at zero equal to −plant(∂_v f); Target P(v)=−i·deriv
   is therefore +i·plant(∂_v f). Normal coordinate 3 gives
   strong right derivative of the literal E(t) orbit equal
   −plant(∂_3 f), and the actual generator's exact right
   derivative characterization gives H plant(f)=plant(∂_3 f).
   Both images of compact words are in the same compact word
   span. This identifies actual values with exact graph domain
   witnesses, including all signs and original label lists.
4. **CompactMixedMomentum**. Using actual P_3=H and tangent
   coordinate derivatives, the literal finite compact plant
   span is contained in every coordinate momentum domain and
   their common domain, and each coordinate action maps it
   into itself. Exact prior all-direction linearity gives the
   same for every real d∈Paper.Space. For any finite ordered list
   of directions (arbitrary repeated or time directions), every
   vector in the single compact span thus lies in the domain of
   the full iterated product and returns to that span. The
   theorem contains actual intermediate LinearPMap domain
   witnesses, with unique final output; it is not a formal
   expression applying unbounded maps to arbitrary Hilbert
   vectors. By earlier density, this common invariant span is
   dense. We do not assert global equality of differently
   ordered unbounded products or joint mixed graph-norm
   density; prior H^k graph-core proof remains intact.
5. **JointWordLeibniz**. The actual concatenated joint tensor
   satisfies ∂_d(f⊗g)=(∂_d f)⊗g+f⊗(∂_d g), using the exact
   common-displacement path derivative and actual tensor
   pointwise product. This includes zero-length factors and
   can be iterated as a finite Leibniz sum. No assumed
   factorization of general joint tests.

## Unchanged difficult physical supplier

This is the compact *smeared Target field* translation-momentum
domain, not the full current multiplet of ForwardCone/U05.
Existing original normalized/corrected canonical continuum source,
PSD, and translation/diagonal bounds remain explicit hypotheses.
In particular neither support-preserving differentiation nor the
new mixed domain constructs thin hyperplane point-field insertions,
the enlarged R,J,Jbar,Theta and odd-variation multiplet, measured
current residual and independent nonzero normalization (Step25),
physical uncentered separated Ward local flux/contact/short-distance
estimates at e=0, adjoint flux charges, positive mixed SUSY bracket,
joint spectral localization/cone, Lorentz boosts or full quantum
fields. No U10 detector or full Spin(4) assumption used to infer
the cone. No Step19/20 or scientific grade closure claimed.

## Replay

In the already pinned dependency setup, `bash compile-mathlib.sh`
builds only the ten exact local leaves, then `bash replay.sh`
checks all previous manifests and source pins, replays the five
new modules strictly, audits every new declaration for only
propext/Classical.choice/Quot.sound (or no axioms), and runs
the rational polynomial differential identity and mutation test.
The latter is a supplemental sign/index/Leibniz check; it is
not a Schwartz convergence or continuum proof.
