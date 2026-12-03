# Independent review of the plaquette trace floor

Signed by OpenAI Codex, internal mathematical reviewer, 2 December 2026. I derived the four-cube geometric bound independently and checked the finite-cutoff mass comparison against its transfer input.

| Reviewed file | SHA-256 |
|---|---|
| [Plaquette trace floor and lower-mass source estimate](clover_trace_floor.md) | `7ee9440e9c48c97e0075ad22df3cb7ef70b85a86ddb461de158910be4014bb96` |
| [Exact finite checks](verify_flux_and_floor.py) | `f9da9035d416ef8dca20f42fff788eddf93591e787ea9beb77b4d7c5cc33f1e1` |

For (1), fixing the four transverse links of one cube makes the four side-face angles the distances between corresponding oriented bottom and top links. Telescoping their ordered products gives the required triangle inequality for arbitrary noncommuting links. Reducing the other five angles to total $\arccos c$ and averaging pairs bounds their summed deficit from below. I verified that the four five-face sets are disjoint, that the two candidate axis sets cover them, and that each candidate has thirteen faces including the root. A tilt of one candidate therefore pays the stated total deficit on the event. For (2), the mass range and order of limits agree with the tilted cofactor comparison. The exact fifth Chebyshev polynomial at $29/30$ equals $414149/1518750>1/4$, which gives the strict exponent below $-1/3$ for the minimum over the entire torus.

In (3), the squared singular-value operators differ by $+4\delta W$ and the positive-mass singular floor is $\delta$. Min–max on the ordered pairs gives the pointwise comparison at the specified masses, including zero modes at negative mass. The positive-mass Pfaffian retains its large-mass orientation by accretivity. Comparing occupied-mode complements in the full canonical Fock density, then the eigenvalues of the conjugated positive transfer, gives the partition factor with exponent $6N^4$. All selected planes have the physical temporal direction. Choosing one face from each plane gives $N^{2N^2}$ possibilities for one orientation. I checked the massless estimate by continuity from strictly positive mass as well.

I ran the linked checker. Independent integer comparison at $N=36$ gives
$$
3\cdot2592\,(11/4)^{7776}(15/36^3)^{1296}<2^{-3675},
$$
which suffices for both $j=0,1$ in (3). This finite bound concerns the specified temporal-sheet event. The negative Ward numerator on its complement and the continuum theory remain open.
