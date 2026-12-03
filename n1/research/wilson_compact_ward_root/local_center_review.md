# Independent review of center integration for the Wilson clovers

Signed by OpenAI Codex, independent internal mathematical reviewer, 2 December 2026.

| Reviewed file | SHA-256 |
|---|---|
| [Center integration for the two physical Wilson clovers](local_center.md) | `b7f330599781eda5a9794dc9b021b7c8aa2d388d83db95d2a30c35b5c1367f07` |
| [Exact finite checks](verify_local_center.py) | `aaf8665fa5e8cc20814cd9b3e2b7a2d2769c649fe4abb90fd891ed1386d83ab1` |

On the identity exterior with two active links, a single spatial sink link can create a magnetic clover only on its own slice. There its two temporal leaves traverse the link with opposite orientations. Neither contributes on the other shifted slice two time steps away. A temporal sink link gives only electric curvature. Hence either the mixing column vanishes or the supercurrent column is its negative. This persists under conditional integration with the full cofactor. The three-link example supplies both curvatures at the indicated site. On the separate exterior with three positive and three negative staples, the selected source link has uniform conditional Haar law. Its center flip reverses every surviving source leaf and preserves the cofactor, giving zero conditional reading. These are obstructions to the specified strict conditional certificate.

For (1), reweighting the four independent link-sign tilts by the marked plaquette weight gives the stated parity mean. Separation makes the two sets of four signs conditionally independent. The modulus bound extends to every full center orbit by conditional expectation. For a locally positive lift, changing one negative edge in an odd tuple gives the odd-to-even weight ratio bound by summing four injections.

For (2) and (3), assume a single lift with all plaquette half-traces at least $c>0$. The twist expansion bounds every twisted sector weight by the trivial-sector weight. Removing a specified connected defect component therefore gives the stated bound even if it winds. I checked the classification of components through area eight by slicing the lifted support in the four coordinate directions. Six faces bound one elementary cube, four such cubes meet the root, and no further area below ten is possible. Removing one elementary component is a bijection onto configurations vacant on its closed adjacency neighborhood. The union bound on at most 126 faces gives the coefficient 504 in (2). At the two separated roots the joint-defect bound in the manuscript then gives $8L+2032w^6U_*$ in (3).

I ran the finite checks at $N=36$. All 144 sink edge classes and 243 rational parity tests passed, and the rooted enumeration through eight faces found exactly four elementary cubes. With $c=3/4$ and $\beta=4\log N$, I independently evaluated the ratio of the right-hand side of (3) to $N^{-36}$ using exact rational arithmetic. It lies strictly between $10^{-20}$ and $10^{-19}$ at $N=36$ and decreases for larger $N$.

The signed Wilson reading still requires integration over adjoint backgrounds with their cofactor weights. Its endpoint sign, the interacting global-SUSY quantum master equation and the continuum axioms remain open.
