# Step16 joint-test analytic suppliers (local preparation)

Human operator Renko6626; OpenAI native inherited-model subagent; explicit Astra
override unavailable on this account. No Codex process, GitHub write, claim,
change of owner code, or scientific score.

## Exact input pins

- Main 55e2bc6661418f7c8ba06e46b59394c7bd7e5a5d; PR #1639 owner branch
  bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c.
- Main source:
  n1/research/overlap_adjoint_20261205/overlap_schedule_limits_dec26.md
  blob 6cb1cb6755310124994ad9b99596bf95b2c66336, §1 and §§4–5,
  especially (8), product-profile estimates and Fourier lifting in §4, (11).
- Same source:
  overlap_schedule_products_dec26.md blob 6e9b4c707fe61b3e652d119cd70eb058fc749b41,
  localized scalar replacements and all coincident products. The finite sum
  lemmas preserve arbitrary signed complex coefficients but do not prove the
  equivalence of this local replacement prescription and raw Target fields.
- Owner's formal/overlay/Paper/Target.lean blob
  3eae9ed00cd7d846fecfd394bc818743f6308a6a, lines 69–77.
- Lean 4.32.0 (toolchain commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35);
  Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.

## What is proved, no sorry/new axiom

LatticeWeight.lean separately proves all the following items in the pinned
Mathlib environment:

1. Exact lattice box count and summability of W_d(n) =
   (1 + max_i |n_i|)^(-d-2) on Fin d → ℤ; every finite partial sum, hence
   the full series, is bounded by 2*2^d. Proof uses the entire box as
   a shell-majorant (2r+1)^d ≤ 2^d*(r+1)^d and telescoping bound
   (r+1)^-2 ≤ 2[(r+1)^-1-(r+2)^-1]. This also includes k=0.
2. Exchange of a convergent countable test sum with any *finite* signed
   lattice evaluation sum, no positivity assumption and no factorization.
3. Quantitative local joint Fourier lift: if coefficient c_n is bounded
   A*(1+radius)^-(m+d+2), and the actual compact product-profile expectation
   grows B*(1+radius)^m, joint finite evaluation ≤ A B 2*2^d.
   This is an actual evaluation lemma; it does not construct the Fourier
   expansion or prove the coefficient bound by integration by parts itself.
4. Exact test geometry JointSpace k = Fin k → EuclideanSpace ℝ (Fin 4),
   definition of integer translationCenter with flattening
   finProdFinEquiv : Fin 4 × Fin k ≃ Fin (4*k), and proof that
   radius(n) ≤ ‖translationCenter k n‖. When x is within R of the center,
   proof gives (1+radius)^s ≤ (1+R)^s*(1+‖x‖)^s with s=4k+2.
5. Canonical Schwartz seminorm rectangle bound for all localized
   derivatives through r; use Mathlib's one_add_le_sup_seminorm_apply.
   Uniform translated-bump Leibniz estimate multiplies by at most
   B 2^r with B a uniform bump derivative bound across all orders ≤r.
   The radius relation is applied only when a bump derivative is nonzero,
   not at arbitrary remote x. The resulting norm is explicitly
   ≤ 2^r B (1+R)^s 2^s seminormRect(s,r)(f) W_{4k}(n).
6. Conditional finite lattice globalization with same fixed site
   coefficients; partition unity at actual finite evaluation locations
   and the uniform local bound are hypotheses.
7. **Post-limit globalization in correct order.** Construct a genuine
   continuous complex-linear Schwartz functional from linear compact-limit
   localized maps A_n acting on the original joint Schwartz tests.
   Once their local jet bound holds, step 5 gives summable norms and
   the sum is continuous by the canonical rectangle seminorm with
   explicit 2*2^(4k) factor. The theorem postLimit_compact_agrees
   identifies the resulting CLM with the actual common selected compact
   limit, given eventual finite partition equality and convergence of
   each piece. This avoids reversing the cutoff and volume limit or
   assuming globally uniform estimates before the written theorem gives
   them.

## Actual Paper.Target adapter

At lines 74–77 of the pinned Target source, for fixed N,a,β,c,Z,k,l, set
I = Fin k → Lattice N, p(x)(j) = Paper.position a (x j), and

w(x) = (a:ℂ)^(4*k) *
       Paper.expectation β c
         (fun U => (List.ofFn (fun j =>
           ∑ m, Z (l j) m • Paper.latticeField (x j) U m)).prod).

Then Paper.latticeCorrelation ... f = ∑ x, w x * f (p x) by
unfolding latticeCorrelation and commutative complex multiplication.
All contact and fermion signs present in the polynomial remain in w.
No inverse of D is formed and no pointwise division by the field Pfaffian
is made. This exact adapter is simple but has NOT been typechecked with
the actual owner modules in this packet; the full owner assembly is
separate root work. More importantly, the written Products prescription
can add finite local scalar contact replacements not present in a raw
product of latticeField. One must prove equality or use the actual
joint contact-completed coefficients/functionals. Nothing here identifies
them by assertion.

## Remaining named mathematical input

(a) Establish actual joint compact bound using product profile bound
(8) of Limits, preserving every ordered graded product and internal
coincidence; construct cutoffs and periodized joint Fourier test, prove
its pointwise Fourier HasSum with exact coefficient norm estimate. The
algebra of the decay exponent is checked: m = p(D+1+ceil Δ), d=4p,
so m+d+2=(D+5+ceil Δ)p+2 exactly r in §1. No approximation of exponent.

(b) Construct actual smooth integer-translate partition with fixed
support margin, uniform derivatives all i≤r, derivative support condition
and finite active support for compact tests. A natural construction
is product over all 4p coordinates of ϱ(t-n)/∑_{m∈ℤ}ϱ(t-m) with
smooth compact ϱ supported [-1,1], positive on [-1/2,1/2]. The denominator
is positive, smooth, 1-periodic and locally finite. The product gives
pointwise partition, uniform derivatives and fixed product-cell support,
but this construction is not formalized here. If using all 4p coordinate
cubes [-1,1], each spacetime 4-vector has Euclidean radius ≤2, so
JointSpace sup norm has radius ≤2 independently of p.

(c) The source theorem takes microscopic cutoff limits at retained
periods first; uniform bound for translated support holds after sufficiently
large periods for each prescribed family of translates. The optional
finiteEval_schwartz_partition_bound **cannot** be instantiated by
assuming all-translate uniform bound at every finite period; that
requires a separate supplier. Use postLimit_schwartz and compact_agrees
for the source order. This yields a global *extension* of compact limit,
not arbitrary Schwartz convergence of raw finite correlators without
a uniform-tail argument. Current Target convergence is only
compactly supported TimeOrdered tests, so even convergence in that
theorem cannot determine diagonal terms by itself. Separate contact
prescription must come from Products, not a uniqueness argument.

## Replay

From issue1655-review/flat-assembled:
  export PATH=$LEAN_432_BIN:$PATH
  set -o pipefail
  lake env lean ../step16-prep/joint/LatticeWeight.lean | tee ../step16-prep/joint/latticeweight.log

Observed Lean EXIT0, no compiler warnings, 18 print-axioms lines:
each exactly propext, Classical.choice, Quot.sound. This is not a full
Paper proof. No extra dependencies were built by this worker.
