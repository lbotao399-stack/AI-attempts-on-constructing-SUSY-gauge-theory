# Compensation and the cutoff subsequence at a fixed coupling

## Which constant is divided out?

Write $v_i$ for the **scalar** field `(G i).v` of the effective
action and use `H.v i` for its Fock density. These objects have
different types. The same scalar $\exp(-v_0)$ multiplies every
density of this finite history. The telescoping identity is

$$
\exp(-v_0)=\exp(v_i-v_0)\exp(-v_i),\qquad
\Re(v_i-v_0)=\sum_{j<i}(\Re v_{j+1}-\Re v_j).
$$

[MeshPrice](MeshPrice.lean) uses the absolute increments. A one-sided
payment also suffices. From $0<\rho_j$ and
$|\exp(v_{j+1})|\rho_j\le |\exp(v_j)|$,
`mesh_paid_chain` gives $\Re(v_i-v_0)\le-\sum_{j<i}\log\rho_j$.

For the two-sided estimate, each term is bounded by
$C(x_j)\,\#\text{sites}_j$ from `Parcel.perSite`. Here $x_j$ is
`hat R.L x j`, and sites are counted on the *doubled* lattice.
If $C(x_j)\le A(L^4-1)$, the sum costs at most
$A(\#\text{sites}_i-\#\text{sites}_0)$ by the exact factor $L^4$
between adjacent volumes. This last simplification is optional.
The subsequence uses the finite sum at each fixed $i$.

## Data of one finite trajectory

[MeshFrost](MeshFrost.lean) reconstructs `Graph.Ledger` for
`Window.extensive_price`. In particular the zero slip has a zero
budget and the three quadratic bounds use the minimum of the rates
and the maximum of the costs. The path is the one at depth $k-i$.
[MeshPerSite](MeshPerSite.lean) collects the inputs in `MeshCosts`.
The intended projections from the paper's finite history are listed below.

| Input | Original projection |
| --- | --- |
| Month and lower bound on height | `H.month`, `P.height` |
| Evaluation of the Fock density | `H.slot hi` and the definition of `H.effective` |
| Ordinary, slip and large-field bounds | `(H.steps.pull.note i hi).buoy`, `.tone`, `.nite` |
| Budget, path, gluino, gauge action | `(H.steps.pull.owns i hi).width`, `.path`, `.taste`, `.fund` |
| Inverse coupling interval | `H.steps.pull.sift i hi` |
| Change in the extracted scalar | `H.steps.perSite j hj` |

The proof takes these estimates and the finite recurrence as inputs.
The component replay does not import `Paper.Step13` or certify the
instantiation with its existential histories. Neither the bound on
the compensated vector nor a bound on its normalized version is an
input to `mesh_uniform_bound`.

## Subsequence and local insertions

[OrbitDual](OrbitDual.lean) integrates each compensated density against
the $L^1$ space of operator marks. Its dual norm is bounded by the
essential supremum of the compensated vector norm.
[OrbitUnscaled](OrbitUnscaled.lean) uses the separability of those
spaces and one subsequence for the countable collection of periods and
levels. Evaluation at the identity yields the compensated partition
function. [MeshVacuum](MeshVacuum.lean) proves that its limit is the
same at every retained level of the period, by the exact massless
partition identity along the trajectory.

At a nonzero limit $z$ the modulus of the compensated partition
function is eventually at least $|z|/2$. Thus a uniform bound $b_i$ on
the compensated vector gives $2b_i/|z|$ on the normalized one.
[OrbitDivision](OrbitDivision.lean) also gives convergence of every
normalized retained operator reading. Nonvanishing at each finite
cutoff alone would not justify this division in the limit.

[MeshLocal](MeshLocal.lean) gives a sufficient remaining estimate for a
smeared product of local fields on the sharp trajectory. For every
positive tolerance, find one level and one integrable operator there
such that the $L^1$ error between the blocked insertion and that
operator acting on the vacuum, multiplied by $|\exp(-v_0)|$, is
eventually below the tolerance. This implies convergence of the
compensated numerator even at $z=0$. The subsequence is chosen before
the word, its smearing and its mixing matrices.

The estimate for general fine insertions is still open. Other open
parts of Step 14 include local uniformity in the prescribed coupling
and transfer to the smooth lattice theory. The microscopic event in
[HiddenFlow](HiddenFlow.lean) tests the exact `Pressure.temp`,
`Vale.hat`, `cell` and `flowAction`. It prevents a transfer by
uniform comparison of probabilities of all fine events.
