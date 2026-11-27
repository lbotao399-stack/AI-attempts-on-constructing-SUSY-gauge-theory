# Neumann box curvature and fixed-terminal site tag expansion

B08: `SPARSE_BOX_COVERAGE.md` extends the weighted curvature sufficient
condition to disjoint boxes. Separating the mean mode from the Neumann
inverse makes the leakage scale with defect mass divided by box volume.
An explicit regular sparse family at beta∼log N permits order N⁴/beta
fixed small noncommuting pockets. The AP plane-wave obstruction bounds
the scope of this *form certificate*, and is not a negative Pfaffian
or a Wilson ensemble estimate. Independent exact checks on three
four-dimensional boxes ran with
`OPENBLAS_NUM_THREADS=1 python -W error -B neumann_capacity_qa.py`.

C15: in `c15_native_bond_fixture`, the three marked edges in
`connected_third.py` are a **local** exact mixed response with frozen zero
outside, not a universal third derivative. Connected subdivision with
repeated same-edge contacts was checked by direct signature sums.
A separate theorem for the **full** site tag posterior at fixed U,V and
positive independent original reference priors has complex radius at
least 1/237 for penalty 2. It retains all edges incident to pinned sites.
Putting the already complete common β zero coefficients into the analytic
tail gives a posterior interval [0.74404,0.74411] at β=1/8000 for the
fixed finite fixture. The larger real-coupling boundary contraction
(q≤8 tanh(2/17)<1) is a different argument, not the complex radius.
No signed fermionic measure or tagged gauge history law verified.
Replay with Python+mpmath from that directory:
`python -W error -B -m unittest -q test_connected_third test_pinned_polymer`
and `python -W error -B controlled_positive_beta.py`, independently passed.
