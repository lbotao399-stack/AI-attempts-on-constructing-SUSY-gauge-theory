# Lower M,N,PC direct vs lower Ward common-parameter gradient defect (Dec29)

Continuation of the independent ordinary lower square/held partial benchmark. It evaluates the longitudinal component directly versus the previously derived complete lower source Ward representation in the SAME auxiliary common Schwinger λ integration. It shows the naive parameter prescription violates even the pure polynomial-gradient lower tests, which limits any physical interpretation of its scalar P cancellation. This is **not** a physical contact correction and not a counterexample to the formal LLC differential.

## 1. Same literal lower inputs and ordered monitor

Use the five literal source lists and selected A/B/PC spin jet colors in the accompanying lower square/force note. In the direct high gradient response set b=l in the exact ordered spin numerator −γ(p)γ(b)γ(r)γ(v_g) and full Wilson/clover/background-force variation
 M=−K(n b·m−m b·n)−i[(2k+l)·b v_g+2l v_g·b−2b l·v_g].
Retain the full direct source covariance grouping previously checked for P. The exact complete lower representation instead uses the polarized lower source derivative with response iγ(p)γ(v_g) and the −c_XY=+2 ordered factor. For every source term sum both possible responding P-type spin slots and every ordered emitted color permutation with spectator exactly the selected remaining spin. As in the previous P tests, the same canonical coefficient and raw color ordering produce the direct minus sign and the lower +2 (not inferred by requiring equality). Distinguish responding/held colors from their actual Taylor degree counts.

Use the same two types of gradient Fourier test: the polynomial gradient with generator 2 f(p·x)^(e+1)/(e+1)!, and the true Maxwell longitudinal H0 with its diagonal Fourier scalar inversion. For H0 the Gaussian generator ratio is −(e+1)/(2 l²) relative to that polynomial, and the moment integral replaces the derivative-index e+1 by e in the radial endpoint normalization, exactly as in the earlier scalar P Ward-defect note. No new local coefficient is fit. Use the same Gaussian common-total-scale Beta/endpoint radial prescription for both direct and lower kernels. In each table the entries are stripped finite scalar integrals, before their common ordinary source units.

## 2. Exact results

For the test polynomial gradient, both direct and lower have UV=0 and soft=0 in every monitor. Nevertheless the finite direct result is not the lower result:
| monitor | direct finite | lower finite | difference |
|---|---:|---:|---:|
| M1 | −2/3 | 0 | −2/3 |
| M2 | −1/2 | 0 | −1/2 |
| N1 | 2/3 | 0 | 2/3 |
| N2 | 1/6 | 0 | 1/6 |
| PC | −1/3 | 0 | −1/3 |

For the true nonlocal H0 test, UV and soft are again equal between direct and lower (soft0), but finite parts differ:
| monitor | common UV | direct finite | lower finite | difference |
|---|---:|---:|---:|---:|
| M1 | 1/6 | 2/9 | −1/9 | 1/3 |
| M2 | 0 | 1/6 | 0 | 1/6 |
| N1 | 1/6 | −1/9 | −1/9 | 0 |
| N2 | −1/9 | −7/54 | 1/27 | −1/6 |
| PC | −1/12 | 1/18 | 1/18 | 0 |

All apparent power-UV terms cancel exactly in this common parameter integrand before integration. Thus vanishing/equality of residues does NOT guarantee a gauge-compatible finite prescription, even with a smooth polynomial generator and no remaining explicit logarithmic singularity. The earlier P scalar polynomial-gradient direct/lower agreement at zero is a special test, not a general Ward theorem. The actual H0 comparison has the same profile-log-shift cancellation in differences as previously shown because UV residues agree; the polynomial gradient UV/soft zero likewise leaves no common profile-log shift. The underlying complete ordinary gauge source Ward (including moving spin endpoints, physical source profile/lower receiver and proper subtraction) constrains the actual representation, but these differences are calculations of its violation by the naive direct cutoff, not numbers to add to a physical operator as counterterms. A genuine covariant UV extension must be specified independently.

## 3. Reproduction and scope

check_twist_comparison_BS_lower_MN_PC_ordinary_gradient_Ward_defect_dec29.py, 5020 bytes, SHA256 46a70457ef2977b438894b260b7d2c2b0d9bd955a6b8f963633e1c4fc2ab3684. Run four combinations of two args H0=0/1, DIRECT=0/1. Author exact tables obtained for all four; asserts total UV, soft, finite parts and vanishing power-UV coefficients. The new generic source formula is the same as the separately verified held partial extension that reproduces the original P source. This further distinguishes the ordinary partial scalar cancellation from a fully renormalized ordinary action on the lower-vector sector. It says nothing numerical about actual selected physical qP, Q2, or the user's total ring. No score.
