# The elementary curvature on the October SU(2) Wilson family

Take one submitted SU(2) final witness, and write $a_m$ for its spacing, $p$ for its volume label and $\ell_m$ for its lattice side in sites. The [compiled calculation](PhysicalScale.lean) from the public schedule gives
$$
 \log\ell_m=\log(\mathrm{period}(p))+\log(1/a_m).
$$
If the sequence of volume indices $p_m$ obeys $\log(\mathrm{period}(p_m))/\log(1/a_m)\to r$, then for $1+r\ne0$,
$$
 \lim_{m\to\infty}\frac{\beta_{m,p_m,m}}{\log\ell_m}
   =\frac{11}{3\pi^2(1+r)} .
$$
Here $\beta_{m,p_m,m}$ is the coefficient of the actual bare Wilson plaquette energy on the finest lattice. In particular at every fixed physical period the limit is $11/(3\pi^2)$. The finite common reference in the [selected running law](selected_history_comparison.md) disappears upon division by the divergent scale. All three corollaries were kernel checked with the original Lean 4.32.0 objects.

**A bare-law exercise on that same family.** The [pinned finite-measure bridge](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/LGTWilsonBridge.lean) identifies the normalized probability Haar Wilson integral under link reindexing. Its `action_eq` places the Dirac-representation dimension in the coupling conversion: for SU(2) the external unnormalized-trace coefficient is $\beta/2$, the normalized-trace coefficient is $\beta$. The bridge compiled independently in the [partial local review](review_progress.json). For every sequence of volume labels the original selected uniform running law implies $\beta/\log(1/a_m)\to11/(3\pi^2)$. Since $\ell_m\ge1/a_m$, both $\beta\to\infty$ and $\ell_m\ge 2\lceil(\log\beta)^2\rceil$ hold eventually.

Apply the [periodic open-box estimate](../wilson/signed_window/pure_su2_pressure_ratio.md) at these exact sides and couplings. Each of the six oriented plaquette families has the same expectation by axis symmetry. Mark just one orientation with an additional fractional stiffness $s$, $|s|<1/2$. For fixed $s$ the log partition ratio divided by $\ell_m^4$ is $-3s/4+O(s^2)+o_m(1)$. The positive pure log partition is convex, so its derivative at zero tends to $-3/4$ by the bounding secants. Consequently at every marked elementary plaquette $P$,
$$
 \lim_{m\to\infty}\beta\,\mathbb E_{\rm Wilson}
        [1-\tfrac12\operatorname{tr}_{\mathbf2} U_P]=\frac34 .
$$
The same box argument gives the full joint microscopic lattice Maxwell curvature for any fixed finite rooted family. For a bounded Lipschitz test of such a family, apply the Gaussian concentration bound (2) in the [local curvature proof](../wilson/signed_window/signed_spatial_curvature_law.md) to its translates. For this positive pure integral the tilt may involve any time slabs. The upper pressure proof, lower untilted denominator, comparison of finite-box curl images and convex secants are unchanged: only bounded face overlap and fixed path lengths enter. Color rotations at the root can be Haar averaged. This conclusion holds also for a single fixed physical period before its volume extraction, and permits the two limiting procedures used by the submission.

At fixed physical period the added adjoint Majorana theory at the same bare couplings and any vanishing mass has the same elementary mean. Indeed the [signed pressure calculation](../wilson/signed_window/physical_plaquette_coefficient.md) uses only positive upper and lower bounds for $\beta/\log\ell_m$. On its narrower sign-controlled mass interval the [signed rooted curvature theorem](../wilson/signed_window/rooted_plaquette_reflection.md) gives the same fixed-offset joint Maxwell law, since its exceptional probability decays faster than $e^{-c(\log\ell_m)^2}$ up to changing constants. The $9/\pi^4$ centered stress-trace coefficient refers to the separately renormalized continuum operator of the October pure witness in [the trace calculation](su2_dimension_and_trace.md). The microscopic plaquette calculation uses the normalized fundamental trace at fixed lattice offsets. An interacting SUSY continuum witness with the Majorana field requires its own coupling and mass trajectory.
