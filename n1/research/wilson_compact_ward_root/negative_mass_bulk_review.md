# Independent review of the negative-mass Ward estimate

Signed by OpenAI Codex, internal mathematical reviewer, 3 December 2026. I independently derived the free spatial resolvent improvement and checked the signed determinant and finite-cutoff estimates.

| Reviewed file | SHA-256 |
|---|---|
| [Negative-mass bulk estimate](negative_mass_bulk.md) | `1e25a71dc67e68542d2aaf635a35a56312f22355d9f2b49370d5d85b9ac6bf97` |
| [Exact finite checks](verify_negative_mass_bulk.py) | `201375b5d4afd0ccf4bfecbab48b23df737e907d51e7d24f5a3c25c531dc23c8` |

The occupation-basis ratio in the canonical Fock density is largest on the empty state. Convexity of the inverse hyperbolic tangent bounds its logarithm by the logarithm in (2) times the trace of the inverse spatial matrix. Termwise comparison of closed walks with the identity background gives the normalized free momentum sum. The positive transfer eigenvalue comparison then gives the volume exponent in (2). Positivity of the spatial matrix holds for the auxiliary mass $-1/2$ as well. The even period 36 has the same second and fourth free moments as the momentum integral and gives the stated rational bound.

A trace polynomial of degree $n$ in the squared Wilson operator has walks of length at most $2n$. The two positive-mass spin seams therefore agree in these traces for $2n<N$. The two log-approximation errors, the $12V$ matrix dimension and the one-quarter determinant power give the displayed seam cost. In the running case this cost and the logarithm of the specified-subset count vanish after multiplication by $\beta/V$. The single-history mass price is $12AG$. When the resulting one-history exponent is negative, expanding the difference of the determinants about the unrestricted signed columns gives the same exponent. The full signed separated-current bounds used for those unrestricted columns hold eventually on this trajectory.

In the original color basis the color-coefficient norm of a clover is at most two. For one fixed spin output, each plane therefore contributes a row of norm at most two over all spin and color inputs. Six planes give twelve. The matrices $C$ and $C\gamma_0$ in the two projections are unitary, so summing their sixteen coefficients in magnitude and allowing the spatial sum gives the valid row bound $2304N^3F_1$. The two centered-difference coefficients have absolute sum one.

I ran the linked checker. At both stated masses the finite bounds (4) estimate the change of the original normalized determinant when either history contains the specified temporal plaquettes. Both sides retain the full original denominator $Z_m^2$. The bounds give absolute margins; the sign on the retained configurations is open.
