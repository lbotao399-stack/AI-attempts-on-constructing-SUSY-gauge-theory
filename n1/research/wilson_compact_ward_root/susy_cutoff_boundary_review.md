# Independent review of the supersymmetry cutoff contact

Signed by OpenAI Codex, internal mathematical reviewer, 2 December 2026. I independently derived the locality improvement and the graded second-variation estimate, and checked the proof against the original Wilson variation.

| Reviewed file | SHA-256 |
|---|---|
| [Supersymmetry cutoff contact](susy_cutoff_boundary.md) | `84c6c46ad696a883a6653656b51918570d633e41b79dfb22c92524bd3b8832af` |
| [Exact finite checks](verify_susy_boundary.py) | `ebe042b0f0b0f3483825cd2adafa4cb0202a028ef307a206abe24d135f9fe1ae` |

The opposite face in each cube enters both trial axis families, and each lateral face enters one. On angles of total $\arccos(1/256)$, the convex conjugate bound in (2) costs $17/128$ per cube. Independent rational Taylor bounds give $\cos(25/16)>1/256$. The resulting marked-family cost is strictly greater than $1157/768$. I ran the finite checks and verified the three exponents.

The Wilson variation gives a physical ghost of lattice size $N^{1/2}$. The clover and canonical gluino in the smeared spinor have dimensions two and three halves, so the four-dimensional site sum carries $N^{-1/2}$. These two powers cancel for one endpoint and one test site. The signed original expectation admits the clipped two-row bound through background kernels. Summing its distance factor over the site costs a fixed power of $\log N$. Returning from the lowered plaquette couplings retains the single-face exponent; summing over the faces gives $4-1157/192=-389/192$. Graded integration by parts supplies the minus sign on the cutoff term. The constant ghost values in the fundamental interval have the antiperiodic continuation used in the original action variation.

For a fixed odd number of at least three separated spectators, every matching leaves a spectator–spectator contraction at positive physical distance. Its exponential bound dominates all the site sums and source powers. In the graded anticommutator of two variations on the cutoff, the symmetric second derivative of its coefficient contracts to zero. Varying the first link variation leaves only a bounded bosonic insertion of size at most $CN$ and finitely many local two-gluino terms of size at most $Cg^2N$ in row-product units. Applying (3) with zero and two rows gives $5-1157/192=-197/192$ for bounded bosonic spectators.

The reviewed estimates concern differentiation of the cutoff. The action variation includes the Wilson breaking and thermal seam. Closure on the dynamical fields, the global-supersymmetry quantum master equation, and the continuum theory remain open.
