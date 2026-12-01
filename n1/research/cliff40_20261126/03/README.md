# Cliff40-03: an admitted curved-history fluctuation domain

Task: [#137](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/137).
Parent: #116. Route: Wilson--Majorana. Frozen milestone: C15.
Base: 8a3955f7e378c1e7779e4e9123f4a83a8ce63e84.
Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro, /root/gap137.
Date: 26 November 2026, Asia/Shanghai.

## Result

[The complete calculation](admitted_curved_history.md) proves:

- The exact massless free Wilson fluctuation gap on any selected changing
  odd calendar. At the step following ratios \(L_1,\ldots,L_j\), its
  lower bound is
  \[
  \operatorname{Re}[D_j(1)+Q_{j+1}(1)^TQ_{j+1}(1)]
  \ge
  \frac{32}{9\pi^2L_jL_{j+1}^3(L_{j+1}^2-1)}I.
  \]
  The bound is independent of volume and earlier history length. It
  depends on the adjacent ratios. The complete contact, alias sum,
  thermal seam, spin and adjoint color content remain present.
- An explicit curved-input inequality and resolvent propagation bound,
  equations (19)--(24), involving the complete generated quadratic
  correction. This is a conditional admission criterion for effective
  inputs, with a proved bare base case.
- A nonempty neighborhood of actual sequential curved Schur histories
  for every finite calendar, including both signs of the bare mass.
  For the constant ratio-three example, a sufficient exact condition is
  \[
  |m|+25\epsilon\le
  \frac1{5832\,51018336^j}.
  \]
  Every one of the \(j+1\) tested fluctuations then has accretivity
  margin \(1/5832\). With interactions, the full generated quadratic
  correction at each completed step must also be at most \(\epsilon\);
  in the pure sequential fermion Schur history it is zero exactly.
  The link radius decreases with the requested history length.
- A gauge-invariant membership rejection for the existing PR131
  massless compact-history counterexample: its tested coarse adjoint
  plaquette error is \(\sqrt3\), while this tube requires at most
  \(4\epsilon\).

The argument also permits every fixed flat torus holonomy as the
comparison history. Physical zero modes use continuity of the
fluctuation Schur expressions, with no physical inverse at zero.

## Exact finite checks

Run from the repository root:

    python3 -I -B n1/research/cliff40_20261126/03/verify_admitted_history.py

The recorded [certificate](exact_certificate.json) checks integer
centered digits, mixed-ratio contacts, complete finite thermal alias
maps, rational recursion inequalities, a rational curved SU(2) link,
and noncommuting matrix identities in all twelve spin/color coordinates.
The matrix witnesses are algebraic controls, not fitting physical
four-dimensional lattices. The analytic uniform bounds are the
written proof. The source pins and original Git blobs are recorded
in [source_registry.json](source_registry.json).

The author executed this command with Python 3.12.14 and SymPy 1.14.0.
The executed digit, filter and thermal-alias enumerations are
one-dimensional; their four-dimensional extension in the proof is the
tensor product. The certificate's four-dimensional alias cardinalities
are derived counts, not additional executed enumerations. No new Lean
declaration or Lean build is supplied.

## Remaining estimate and handoff

Tasks #139/#146 must bound the complete generated quadratic residual
so that the next equation (19) holds. For the coupled physical step,
#142/#144 must additionally bound the actual conditional expectation
of the Schur defect and its complementary region, with all source and
support prices. Positive compact density does not have support only
inside the displayed tube.

This packet does not establish a depth-independent physical
admission radius, gauge-direction locality, an interacting tuned
trajectory, or full C15. It does not change the regulator, restrict
the path integral, alter any frozen criterion, or request points.
Keep #137 open pending review of its bounded deliverable and the
remaining physical producer. A distinct-agent AI review is separate
from the author's finite checks and is not external human refereeing.
