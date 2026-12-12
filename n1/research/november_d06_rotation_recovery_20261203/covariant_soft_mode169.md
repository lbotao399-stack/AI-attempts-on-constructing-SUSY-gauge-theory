# R169: a positive-energy localized Hessian mode in a genuine coherent retained fiber

D06 Issue #300 / PR #303, Wilson–Majorana, human operator Renko6626; native Astra covariant_soft169. Input a8c4e8e99abf24a1b98b48fd45ecac426eaf90b0; frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Inputs: R168 adaptive_retained_mask168.md, R166 actual_retained_schur166.md and R165 retained_fermion_hessian165.md (pins in R168). No route, credit, or signed conditional claim.

**Claim.** For all sufficiently large compatible finite N and each 0<η≤1 there is an actual noncentral sample in the R168 certified fiber, with curvature supported in a fixed collar, such that the normalized pointwise Hessian on the selected group has a normalized eigenvector of eigenvalue η/2 and parity-step-two modulus Dirichlet energy ≥1/4. Thus there is no deterministic O(η) gradient budget on that spectral window based only on the certification and the R168 sparse count.

Take S the full first F4 color; choose any nonempty conflict-free group B of the second F4 color from R168, e∈B. All retained links outside B are +I. The local certificate for each B coordinate sees coefficient norms and centers A_j=5I, D_l=I in the all-positive group frame; no other B coordinate enters any affected first star. Hence G=B on the actual held fiber and all first norms are at least 4 for every U_G. Keep all G links +I except U_e(θ)=cos θ+i sin θ, θ∈[0,π]. Each of e's six incident plaquettes has a distinct first star: two different elementary faces cannot share these two fixed edges (N≥4). The six variable first norms are exactly r(θ)=sqrt(26+10 cos θ), and no other first norm changes. Outside a bounded collar all links of the first-minimized extension are +I. At least one plaquette is noncentral at every interior θ: oriented with its S link first, a changed plaquette is, up to inversion/conjugation, (5I+U_e)^*/r times U_e, whose imaginary part is 5 sin θ/r. All changes are inside the union of original e faces and the at most six first stars, so the R168 count on every box is O(1) regardless of which marks inside this collar cross the threshold. One can take the original active sample equal to the first minima for that deterministic claim; there is no probability lower bound for a neighborhood with volume-growing restrictions.

Write Z(k)=∫exp(k Re q)dq, m(k)=Z'(k)/Z(k)→1 as k→∞ by spherical Laplace cap bounds. The normalized retained pure-gauge negative log Hessian is block diagonal on G by exact star factorization. At every coordinate f≠e its unchanged block is 5m(6β)I (six identical star contributions: r''(0)=−5/6 for any unit left tangent), at all θ. At e the θ=0 block is the same. At θ=π the unit radial tangent Rayleigh is −(15/2)m(4β), since r'(π)=0 and r''(π)=5/4. R165 yields operator norm ≤CH/β=o(1) on the complete normalized residual fermion Hessian, including off-diagonal blocks, at every θ. Thus the actual real symmetric normalized Hessian F(θ) on G is smooth in the left frames, and its lowest eigenvalue is continuous by the variational principle (1-Lipschitz in matrix norm), at least 3 at 0 and negative at π for sufficiently large β. The intermediate value theorem yields interior θ with minimum η/2.

Let a be a normalized lowest eigenvector there. Decompose a=(a_e,a_off). With P the off-e projection, the projected eigen-equation is (5m(6β)−η/2)a_off=−P E a, where E is the normalized full residual Hessian and ||E||≤CH/β. The left coefficient is at least 4−η/2, so ||a_off||≤(CH/β)/(4−η/2). For any one same-orientation translation e' of e by two sites, e'≠e for even N≥4 and ||a_{e'}||≤||a_off|| (zero if outside G). Thus (||a_e||−||a_{e'}||)²≥1/4 for sufficiently large N. This single edge contributes to the claimed parity-step-two Dirichlet energy, and the same lower bound on modulus differences applies if any orthogonal transports are used for the vector derivative. Taking η=N^(-2/3) contradicts a uniform pointwise budget O(η).

This does **not** contradict R168's true scalar diffusion gap: that proof is integrated Bochner on the original compact fiber and never uses a pointwise convex log density. It does not rule out an annealed/source-tested or more selective gradient result, and does not prove the same positive-window obstruction for the uncompressed full T on the flat-complement period-two graph. It makes no statement about the full physical source expansion or H3; no new G registration or score. In particular, a clean next target would use the integrated diffusion or a quantitatively weighted source test, rather than inferring pointwise regularity of all low-lying genuine Hessian modes from sparse marks and coherence.

Lean companion checks the scalar crossing and the normalized projected-eigenvector-to-gradient arithmetic. It does not formalize the lattice, operator norm input, matrix eigenproblem, or Wilson measure. Verified from stdin in the existing pinned Lean/mathlib toolchain, exit 0:
```
ROOT="$PWD"; cd lean-tools/audit
PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" lake env lean --stdin -t0 -DwarningAsError=true < CovariantSoft169.lean
```
This path is illustrative; in the read-only worker the exact companion contents were piped as a literal heredoc, not read from a newly written local file.

## Stronger marked localization (independently checked)

The crossing can be confined to \(\theta\in(\pi/3,2\pi/3)\).
For \(c=\Re U_e\), write
\(h(c)=\beta^{-1}\log Z(\beta\sqrt{26+10c})\).
In the unit-sphere metric the pure block of the negative Hessian
is \(6c h'(c)I-6h''(c)dc\otimes dc\). The genuine radial variance
satisfies \(m'(k)=O(k^{-2})\) by vMF cap moments, so
\(h'=5m/r\), \(h''=25\beta m'/r^2-25m/r^3<0\) for large beta,
uniformly on the interval. The first endpoint \(c=1/2\) has
positive definite block bounded below by a fixed constant
(\(15 m(\beta\sqrt{31})/\sqrt{31}>2\)); at \(c=-1/2\) a unit
direction in \(\ker dc\) has negative Rayleigh \(<-2\).
Along with the unaffected blocks and the actual \(o(1)\) fermion
term this proves the shorter positive-crossing bracket.

Every affected first-minimizing star there has sum of six
plaquette deficits \(6-r(c)\ge6-\sqrt{31}>3/20\).
Hence the original universal R168 mark actually marks \(e\),
and the normalized soft vector has marked mass at least
\(\|a_e\|^2=1-o(1)\) even with only finitely many marked links
in the collar. This strengthens the pointwise obstruction,
not a claim about the mass-source overlap or an annealed estimate.
See the separate exact analytic audit.
