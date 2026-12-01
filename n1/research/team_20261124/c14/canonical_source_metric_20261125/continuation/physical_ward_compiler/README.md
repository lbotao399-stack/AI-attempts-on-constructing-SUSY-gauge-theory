# Complete physical Wilson Ward-source compiler

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
agent milestone_route_audit. 24 November 2026 (America/Los_Angeles).
Bounded B08 continuation; existing Issues 15 and 78 ownership is unchanged.

The [proof](proof.md) and executable compiler supply the six original
current-source integrands on the full thermal Wilson lattice. At the
smallest valid separated period, `N=6, t=2`, the circuit retains all
1,296 sites, 5,184 SU(2) links and 15,552 Majorana coordinates.

The full-spinor congruence using `gamma1 gamma3` proves that each scalar
integrand is a real rational polynomial before Haar integration, even
on background kernels. Intermediate complex source coefficients are
retained. This discharges the previous scalar-reality input obligation.

The [exact adapter](certificate_adapter.py) supplies a genuine polynomial
expansion algorithm, arbitrary full-source complementary minors and the
complete interface to the published Haar/Bernstein engine. Exceeding an
explicit work limit raises an exception and returns no partial input.
Pfaffian descent uses an explicit stack; long indexing allocations are
charged to the work limit, and the global recursion limit is unchanged.
The exponentially large complete monomial expansion and the physical
compact gauge integral have **not** been executed.

## Executed full-period calculation

```sh
python3 -I -B verify_physical_compiler.py
```

The replay uses exact rational arithmetic and the complete noncommuting
period-six gauge field specified in its source. It checks:

- All 31,104 ordered clover words against independent fundamental matrices.
- All 7,776 clover gauge-covariance identities and every original link/seam.
- All 311,040 entries of the six current-source tensors.
- Exact leading mass coefficients by two independent calculations using the
  full original Wilson matrix.
- Full 15,552-generator saturation, its permutation sign, and fail-closed
  operation limits.

| Channel | Mass degree | Exact coefficient on the declared full field |
|---|---:|---:|
| `c1` | 7773 | `-50073224/244140625` |
| `c2` | 7773 | `15472552/244140625` |
| `s1` | 7774 | `-59108/9765625` |
| `s2` | 7774 | `440692/9765625` |
| `tau1` | 7774 | `9996/390625` |
| `tau2` | 7774 | `-9996/390625` |

The [generated circuit](compiled_period6.json) and
[exact certificate](physical_compiler_certificate.json) distinguish these
finite calculations from a compact gauge integral or critical root.

## Remaining B08 estimate

The new PR93 mass-source theorem gives absolute mixed-source bounds.
A positive lower bound for the full quotient response and a nonzero signed
Ward determinant on the required critical domain remain unproved.
No physical root, trajectory or milestone completion is claimed here.

## Independent review

The [separately attributed internal AI review](independent_review.md)
accepts the compiler, scalar-reality theorem, degree bounds and declared
finite checks at this bounded scope. Its isolated replay reproduced the
frozen circuit and certificate byte for byte. The
[independent checker](verify_compiler_review.py) additionally verifies
original nearly saturated source coefficients, including `7i/50`, and
eight exact kernel vectors on a singular full period-six Wilson background;
the fully saturated source coefficient there remains `1`.

[sources_manifest.json](sources_manifest.json) records immutable inputs.
[author_freeze_manifest.json](author_freeze_manifest.json) preserves the
exact pre-review author manifest. The final
[verification_manifest.json](verification_manifest.json) records the
unchanged scientific files, this review-linked README and the independent
review artifacts. No physical Haar integral or root has been certified.
