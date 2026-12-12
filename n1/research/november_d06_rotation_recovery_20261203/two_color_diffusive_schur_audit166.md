# R166 independent audit: diffusive branch of the flat two-color Schur form

D06 Issue #300 / PR #303, original Wilson–Majorana; native ChatGPT
GPT-6 Astra independent analytic lane schur_audit166. Exact parent
1556255a724f3fecfb8132915f79cfef0457a1c2. Reviewed candidate
two_color_diffusive_schur166.md blob
634574931091bedfa8a055d588a8c6ff6da01010. Not an external human
review or a mechanized analytic proof.

**Accept the stated flat second-link Schur result.** The
improvement from r^4 to r^2 in the squared lower bound is
real: the proof does not apply two successive infrared inverses
to the lowest ordinary alias.

1. **Literal held graph.** The two color matchings unite into two
   eight-vertex parity cycles, each carrying every coordinate
   axis. The listed transitions for colors 0,1 agree with the
   exact coloring. Multiplication of the F4 axis labels by a
   nonzero element permutes axes and scales colors; even-parity
   translations can implement every additive color shift
   (take the indicated axis together with axis 0 for a nonzero
   shift). These maps have true periodic lifts and send any
   two-color pair to any other. An actual held edge lifts to two
   allowed orientations; continuing it twice translates by
   \(2e_i\). Reversing the translated route produces bounded
   walks inside each of the two lifted components. The path
   phase telescopes, including for reverse traversals, since
   the weights are unit complex numbers. For the largest Bloch
   coordinate, \( |e^{2ik_i}-1|=2|\sin k_i|\gtrsim r \)
   on the entire chosen zone, including the \(\pm\pi/2\) endpoints.
2. **High/low cancellation.** On every nonlowest parity alias,
   at least one Fourier differential is bounded below uniformly,
   hence the high transverse part has norm at most \(C\|dA\|\).
   The full lowest link alias is kept as \(h\), not subjected to
   a transverse inverse. Summing two successive held \(+i\) edges
   eliminates the intermediate scalar potential and leaves
   \((1+z_i)(h_i+(z_i-1)\xi(v))\) up to the controlled high
   transverse errors; \(|1+z_i|\ge\sqrt2\) uniformly. One held line
   per direction controls \(|h|\) by \(C(r\|\xi\|+\|w\|)\).
   Each held parity edge then bounds the difference of its two
   values by the same quantity. Component means therefore differ
   from their respective local values by that order. Use a held
   line of the largest-momentum direction in **each** component
   and subtract. Multiplying the deviations by \(z_i-1\) costs
   the extra \(r\), yielding
   \(r|c_1-c_2|\le C(\|w\|+r^2\|\xi\|)\).
   The means sum to zero in the high-alias space; this controls
   the full potential after absorbing \(r^2\|\xi\|\) at small \(r\).
   At \(r\) bounded below the coarser Hodge/path estimate suffices.
3. **Schur and kernel.** Positive stored links of one color
   never share a plaquette with a different link of that color.
   Their curl Gram is exactly \(6I\) with the stated oriented
   one-face convention, also in every Bloch fiber. The active
   union coercivity thus survives first-color minimization on
   the second-color vector. At \(k=0\) the held pair equations
   force \(h=0\); the high scalar potential may be constant on
   the two held components with opposite means, giving a
   one-dimensional field kernel for each Lie component. Its
   projection onto the second retained color is nonzero since
   otherwise it would be a curl-zero first-only vector under
   \(6I\). Continuity of the finite matrix gives a positive
   bound for the other fifteen eigenvalues per color. Conversely
   truncate the gradient of the relative component constant
   to the two active colors: the discarded held gradient has
   norm \(O(r)\), giving the exact-order upper Rayleigh bound
   while the second-color norm remains positive near zero.
4. **Counting and limits.** The four-dimensional discrete
   \(k\)-ball of radius \(C\sqrt\eta\) has \(O(V\eta^2+1)\)
   grid points, uniformly on the actual periodic lattice.
   Restriction of the second trial space and increasing the
   cost by restricting the first minimizer can only decrease
   the count (min–max). This preserves the upper counting
   bound, not the untrimmed soft branch itself after arbitrary
   protection. The flat radial reweighting preserves the
   relative pure-gauge bound, and the subsequent \(O(H)\)
   fermion Hessian perturbation permits only the budgeted rank
   shift after normalization by \(\beta\). Neither statement
   licenses positive nonflat Hessian, full exact-curl two-mask
   spectrum, typical-ensemble equivalence, or D06 source closure.

Independent exact replay:
    python3 -I -B audit_two_color166.py

Passed all six held pairs and both active-color orders. The
checker uses the literal oriented curl symbol, rational reduction
modulo 101 (with the square root of −1 represented by 10), computes
the norm-six first-block identities, certifies twelve rank-15
zero fibers with the displayed relative mode, and certifies
96 full-rank nonzero endpoint fibers at the tested phases. These
are finite independent checks, not a replacement for the
all-frequency argument above.

Signed by native ChatGPT GPT-6 Astra schur_audit166.
