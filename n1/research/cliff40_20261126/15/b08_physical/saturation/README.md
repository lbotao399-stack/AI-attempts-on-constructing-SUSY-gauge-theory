# Complete physical saturation

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
AI authors: ChatGPT, GPT-6 Astra Pro, coordinating and direct-Ward agents.
This is a contribution to frozen B08 under Issue149. It does not close
B08 or change the scientific score.

The [proof](complete_physical_saturation.md) uses the actual first
canonical forest Wilson block on the complete compact fine field and
the original interval \(|m|\le1/2592\). It proves:

- The complete fine/source/retained Gaussian matrix, with the existing
  source row price \(\sqrt{2592}\), has norm at most one.
- After every retained generator is integrated, an original \(2k\)-row
  coefficient is bounded by
  \(\mathcal W_f\,2592^kq^{\max(6V_c-k,0)}\prod_j\|F_j\|_2\),
  where \(q=544239649/544242241\).
- Every original canonical mass mark and the full physical centered
  bare-coupling mark have explicit finite-volume bounds.
- The PR173 actual joint analytic source domain survives complete terminal
  saturation at its existing retained radius two, with bound
  \(\exp(bV_c/2)\) relative to its exact moving lifted normalizer.

The original factor \(3^{-6V_c}\), the oriented measures, original-original
contacts and singular physical operators are included. The bound is
relative to \(H_{\rm lift}\); the unsaturated body equals
\(3^{-6V_c}H_{\rm lift}\). The physical thermal partition satisfies
\(0<Z_{\rm physical}/H_{\rm lift}\le q^{6V_c}\), so these absolute bounds
do not establish a relative current determinant margin.

## Reproduction

Run from this directory:

`python verify_complete_physical_saturation.py --check`

Python and SymPy are required; the recorded exact run used SymPy 1.14.0.
The [certificate](complete_physical_saturation_certificate.json) records
440 exact checks and the hashes of the proof, verifier and registry.
The [source registry](source_registry.json) contains the twelve exact Git
pins and byte identities; all required source mirrors are in `sources/`.

Finite fixtures test the full algebra and its negative controls. The
written operator argument proves the volume-uniform inequalities.
The fixtures are not claimed to be actual Wilson gauge configurations.
The separate review is explicitly an AI review; the coauthor's own
algebra check is not described as independent.
