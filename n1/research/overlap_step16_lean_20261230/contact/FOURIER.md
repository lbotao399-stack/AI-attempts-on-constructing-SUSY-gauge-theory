# Derivative contacts in the local Fourier lift (second-pass supplier)

Status: two actual shortcomings of point-evaluation-only lift addressed in
Lean helper code. No owner files changed, no Codex, no GitHub claim or
submission, no claim Step16 complete. Previous ContactTaylor.lean,
CoverRemainder.lean, README.md kept unchanged.

## Original sources and exact interpretation

- Main 55e2bc6661418f7c8ba06e46b59394c7bd7e5a5d, 
  `n1/research/overlap_adjoint_20261205/overlap_schedule_products_dec26.md`
  6e9b4c707fe61b3e652d119cd70eb058fc749b41, §§2,4,5.
  The starting counterterm for any multi-label subset I has a single
  physical site and derivatives of its external profiles through weight
  w_I-w. Scalar short-lift subtraction (8) uses one common central site.
  In the **whole list**, this is a partial coincidence cluster: slots
  outside I can be arbitrary. The same physical signed readout matters.
- Same main, `overlap_schedule_limits_dec26.md`
  6cb1cb6755310124994ad9b99596bf95b2c66336, §4: localized joint Fourier
  series converges with prescribed derivatives; its coefficients are
  bounded with r = p(D+5+ceil Δ)+2 (source notation).
  Uniform product-profile derivative cost grows with m = p(D+1+ceil Δ),
  joint frequency dimension d = 4p, hence r=m+d+2.
- Owner #1639 bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c,
  `Paper.Target.lean` blob 3eae9ed00cd7d846fecfd394bc818743f6308a6a,
  `Paper.Space` (70), `Paper.latticeCorrelation` (74),
  `Paper.TimeOrdered` (244), `Paper.SuperYangMills` (249).
  Current finite raw form is a signed **point** sum. Products-prescribed
  multi-label Taylor contact completion can require derivative **jets**.
  These need their own interchange and cannot be relabelled point
  evaluations just from continuity.

## What is closed in ContactFourier.lean

1. Define finiteJetContacts with arbitrary finite indexed readouts r:
   complex coefficient a_r; general joint tuple z_r; order n_r;
   arbitrary n_r directions v_r in joint space Y. It is a genuine
   complex continuous linear functional on SchwartzMap Y ℂ, by reuse of
   ContactTaylor.jetEvaluation. Full contact equation is
   T(f)=∑_r a_r D^(n_r)f(z_r)[v_r]. A jet of order zero recovers ordinary
   point evaluation, but higher orders are not replaced by points.

2. Exact Fourier exchange, two sufficient routes:
   - hasSum_finiteJetContacts_of_schwartz: for a genuine HasSum in the
     joint Schwartz topology, map it through the contact CLM.
   - hasSum_fourier_contacts: enough that at each of the finitely many
     readout tuples, the series of order-n_r real Fréchet derivative
     **continuous multilinear maps** converges in norm topology to
     the derivative of f, with complex coefficients c_i. Evaluation is
     continuous linear in the derivative map. Complex source scaling
     commutes with these real derivatives, checked by derivative_scale.
     Finite signed contact sum interchange is proved by finite
     induction, not heuristic exchange with an infinite integral.
     Gives HasSum (fun i => c_i*T(e_i)) (T(f)).

3. Quantitative absolute convergence of mapped scalar jets.
   finiteJetContacts_norm_bound proves ‖T(e_i)‖ ≤ K*growth(i) with
   K=∑_r ‖a_r‖(∏_j ‖v_rj‖)A_r under each derivative norm bound
   ‖D^(n_r)e_i(z_r)‖ ≤ A_r growth(i). Combined with coefficient
   ‖c_i‖≤decay(i) and Summable(decay*growth), 
   summable_norm_fourier_contacts proves absolute summability of
   mapped scalar terms, and fourier_contact_norm_bound (also assuming
   jetwise HasSum to f) proves ‖T(f)‖ ≤ K∑'i decay(i) growth(i).
   decay_growth_cancel checks exact exponent 1/(1+r)^(m+d+2) times
   (1+r)^m = 1/(1+r)^(d+2). This weight is summable on the integer
   frequency lattice by the sibling LatticeWeight result. K depends on
   finite coefficients, directions and derivative bounds; not asserted
   uniform in regulator, period, level, or number of marks.

4. Every subset-collision contact vanishes on strict-time supports,
   not just full-list contacts. onPartialDiagonal s x requires only
   x_i=x_j for indices in s. strictTime_notMem_partialDiagonal gives
   x outside the joint closed support when it has a pair of distinct
   collided marks, since strict order in their time values is then
   impossible. No assumption on spectator positions is required.
   partialJetContacts_eq_zero_strictTime applies to a finite signed sum
   with possibly different subset cluster per contact, and every jet
   order, including normal/transverse derivatives.
   Specialize Y=Fin k→Paper.Space and time(x)=x 3; the support part of
   actual Paper.TimeOrdered is precisely the required strict order.
   k=0 and k=1 have no repeated-label cluster and singleton
   renormalization is separate.
   product_partialDiagonal_derivative_zero proves the separated-group
   version: if two collided slots have disjoint closed supports, a tuple
   misses the product closed support, so every derivative jet at it is
   zero even with arbitrary surviving spectator slots.

## Precise premises not discharged

- Actual smooth, piecewise/cutoff Fourier expansion, coefficient bounds,
  and convergence in the required derivative norm topology at the
  original readouts. A pointwise value expansion alone cannot validate
  the derivative HasSum. Those premises correspond to the written
  smooth Fourier construction in Limits §4, not new physical hypotheses
  that should be hidden inside an artificial target statement.
- Exact contact completion from original multi-label source polynomial,
  local reference scales, Taylor subtractions and graded nilpotent
  exponential including all partition/subset terms, and one normalized
  functional. The raw-to-renormalized difference must really decompose
  into the finite jet forms here (or a separate justified infinite
  summation), with identified singleton fields/renormalization.
  This has not been synthesized from Paper.latticeCorrelation.
- Need actual uniform K/weighted product-profile bound for the selected
  physical limits, not just finite constant at each regulator.
- Need actual geometric statement that each such readout is supported on
  a nontrivial partial diagonal; Taylor algebraic locality above shows
  how it is used, not the reconstruction of all raw physical terms.
- Need extension of the compact-test limit by uniform translates and
  the chosen coincident scheme separately; no unique extension is
  deduced from TimeOrdered values alone (strictTime_contact_ambiguity
  remains the adversarial previous theorem). No circular use of downstream
  sectorwise temperedness.

## Reproduction

Shared Lean 4.32.0 and pinned Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
No new dependency build. Run from issue1655-review/flat-assembled:
```sh
export PATH=$LEAN_432_BIN:$PATH
set -o pipefail
mkdir -p ../step16-prep/contact/.build
lake env lean --root=../step16-prep/contact \
  -o ../step16-prep/contact/.build/ContactTaylor.olean \
  ../step16-prep/contact/ContactTaylor.lean
lake env bash -c 'LEAN_PATH="../step16-prep/contact/.build:$LEAN_PATH" lean ../step16-prep/contact/ContactFourier.lean' \
  2>&1 | tee ../step16-prep/contact/fourier-build.log
```
Both EXIT0. Nine explicit #print axioms reports in ContactFourier.lean
contain only propext, Classical.choice, Quot.sound. Four linter warnings
on unnecessary simpa/unused variables only; no sorry, admit, custom axiom.
ContactTaylor-import.log is the import compilation trace; .build is
disposable local cache, not a research deliverable.
