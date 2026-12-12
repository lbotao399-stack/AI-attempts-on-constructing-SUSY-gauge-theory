# R182 replay receipt

D06 Issue #300 / PR #303, original signed AP/P Wilson–Majorana.
Exact parent b114db28ad688ff252a0eaf2b310e389b8ea0dd3;
observed main 7cd04130c4fd087b984ac7ce257df1064d7c31ed;
frozen D06 acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2.
The relevant #528 actual signed spacetime and two-interval source
blobs are 626607a1cbf3dc60934ca61aba658e8ec6a4ce16 and
d50a387d31d5d97ee7acae78a7f1fea702ab5124; the R181 real \(H^3\)
identity and leading Gaussian root arguments are
9ea1f74a22d42bda6cf06ace4915a0e1a309a6be and
e4f2771ccdf72d58934d01ca6a52cfc6017c6210 respectively.
Observed #531 merged at 54d81960d2b49f1afbc012aaed2ad0c5575915ac,
absorbing the four fixed-read R180/R181 artifacts but not these
last two independent files.

Executed on the cloud environment, no Codex, with Lean 4.36.0
build 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and the existing
mathlib toolchain; command from its Lake project:
`lake env lean -t0 -DwarningAsError=true ABS/SignedTemporalVariation182.lean`.
Exit 0. Eight declarations: forward and backward arbitrary-order
geometric differences, finite first variation telescope and
geometric product inequality, two exact cumulant decompositions,
detector denominator algebra, mixed cancellation. All axiom
prints list only propext, Classical.choice and Quot.sound.
No sorryAx and no custom assumptions. This checks algebra, not the
analytic signed transfer or cutoff passage.

`python3 -I -B check_temporal_variation182.py`, SymPy 1.14.0:
exit 0, 24,288 rational endpoint/kernel assertions (both directions,
orders 1–8, incl. zero and constant algebraic cases); 32 exact
cyclotomic Fourier and nonzero-frequency detector mean assertions;
48 mixed variation assertions for six truly zero-sum thermal
profiles, in addition to their exact zero mean and nontrivial
absolute norm. A preliminary test with a uniform \(N^j\) factor
through all wrapped stencils failed: the finite trace has a contact
cusp. The analytic claim instead uses the true shorter cyclic
gap, permits order-dependent constants, and treats the bounded
collision collar separately. Corrected the check to test that
statement, without removing wrap stencils. No physical Haar
integration or simulation was run.

`python3 -I -B docs/maintenance/research_index.py` then
`python3 -I -B docs/maintenance/research_index.py --check` were
run on the exact branch inventory with the seven new scoped
files and updated scoped README. No change of route,
graded D06 acceptance, G register, main, or other owner files.
