# Actual first raw mass insertion into the regular Wilson heat state

Original main 4bdfc2e66e84f2767eaf084ee90b821a5eedc810;
Heat 811a954fedcb13e86aaf8f6061994c41a71e7e8d §1–4;
charged action 6d9d9c3b0f2f35b0856586b211cf4c278dc2e548 §1;
words 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 §1.
This is a finite same-law regular RAW-input identity and quantitative
pair-jet estimate. No fit, aggregate positivity, or continuum gap.

## Exact full raw mass pair on the lifted free zero

Use X=P_+ J_spin a† + P_- a, C=-J_spin Γ and
B=-X^T C X/2. In the literal free symbol with lifted momentum zero,
H=-Γ and P*=P_-. Every X is then a true excitation of the
P_- filled line: its creation is in P_+, its removal in P_-.
By Heat §1 the actual D0 equals e^-2u B in this mode, with
the same ordered signed pair convention. Thus on this lifted
mode the physical raw factor exp(mB) followed by exp(D0) is
EXACTLY exp((m+e^-2u)B), including all powers. This is a
statement about the zero Taylor symbol, NOT an admitted
antiperiodic zero mode and not a fieldwise cancellation on a
nonflat link configuration. The corresponding normalized scalar
pair read in the coupling coordinates is h²(m+e^-2u).

## Exact finite normal-order equation before integration

On the actual regular reference state choose any orthonormal
relative-excitation basis of ker(P*) and the dual of ran(P*).
Write b_i†, b_i for its excitations and de-excitations. These
are physical CAR operators; no independent auxiliary fields are
introduced. With the order of removal explicit, the same raw B
has normal-ordered decomposition
  B = b0 + (1/2) sum A_ij b_i† b_j†
             + sum M_ij b_i† b_j
             + (1/2) sum C_ij b_j b_i,
A,C antisymmetric. These coefficients are obtained by expanding
the two actual X letters in the particle/hole decomposition,
and commuting the removal past the creation once. The matrix C
in this display denotes only the removal coefficient of B,
not the original physical charge matrix.

Let x_i be the relative exterior coordinates and write
  exp(mB) exp(D0) Psi_* = c(m) exp(x^T Z(m) x / 2)
with c(0)=1 and Z(0)=Z_heat. Locally at m=0 this follows from
the following exact differential equations and uniqueness of
the finite vector ODE:
  Z' = A + M Z + Z M^T + Z C Z,
  c'/c = b0 + (1/2) sum C_ij Z_ij.
Indeed b_i acts as left odd derivative. Applying b_j b_i to the
Gaussian gives [Z_ij − (Zx)_i (Zx)_j] times the Gaussian.
Multiplication by the antisymmetric C yields +Z C Z for the
quadratic and the displayed scalar. This also gives a local
nonzero c without dividing by the integrated vacuum. The
normal-order scalar is the same finite raw input's scalar,
not a new physical normalization. In particular charge-two
input can affect scalar only with total charge zero; the
quadratic Riccati equation keeps all compensating nonlinear
terms rather than commuting arbitrary CAR factors.

At the flat lifted zero, A equals the mass tensor, M=C=b0=0.
Hence the solution gives precisely the all-order identity above.

## Uniform short good-chart bound

Use the original Heat good short ball and relative top heat
estimate in
`np-D3-relative-fitted-heat-mass-top-charge2-dec27.md` §1:
on the entire good physical read ball, in its held tree gauge,
links differ by O(poly(b)t) from identity (including the
prescribed finite weighted derivative directions). For estimating
the short retained path polynomial ONLY, extend outside that
ball by identity. Write δ=poly(b)t including the fixed constants.
This is the same analytical extension argument, not a replacement
of the physical links in the original integral or test roster.

On that extended field the Wilson matrix difference from the flat
operator is O(δ) in operator norm and in the weighted row norm at
a fixed sufficiently small length rate; the range of the Wilson
kernel is fixed. The usual gapped sign contours, with a fixed
spectral margin (free H²≥1; perturbation small), give the same
O(δ) bound for P*−P_flat. One may use weighted ℓ² resolvent bounds
at a stronger fixed rate and convert to weighted row sums at a
smaller rate; in four dimensions the endpoint sum is bounded
uniformly in volume at fixed rate. For complex trial links use
the actual analytic Wilson continuation and inverse contour
resolvent, not an antiholomorphic adjoint.

For coefficient comparison only, identify relative spaces by the
analytic near-identity Kato matrix
  U=(P P0+(1−P)(1−P0)) [1−(P−P0)^2]^-1/2.
The convergent binomial series in the weighted matrix algebra
gives U−1=O(δ), U^-1−1=O(δ), and P U=U P0.
For real fields it is unitary; on the complex chart use its
analytic inverse. This is a mathematical comparison of physical
coefficient coordinates, not changing the slot/frame/selector
in the physical integral. Expanding the actual B then gives
A,M,C,b0 in the fixed P0-relative representation. The noncentral
matrices have bounded weighted row and column norms and their
differences from the flat ones are O(δ), by the finite expansion
of the two X letters and the contour bounds. Scalar b0 has a
rooted local summand; no assertion of a volume-independent bound
on its full trace.

For Z_heat the donor relative estimate gives
  ||Z_heat|| <= H_b=e^-2u poly(b)
in a weaker weight of rate A/b on the admitted good short ball,
with its original fixed finite derivative norms. For differences
from flat, the same proof applies to the derivative along the
extended held chart: contour resolvent differentiations cost
powers of b, and the flat-to-field interpolation costs δ.
Absorb these powers into poly(b), so
  ||Z_heat(U)-Z_heat(flat)|| <= H_b poly(b) δ.
These estimates concern the retained short polynomial; tails
and failed guards keep their donor attachment prices separately.
The weighted row/column norm is submultiplicative and transpose
invariant when both sums are included.

For |m| <= const e^-2u and sufficiently large b the Riccati
equation on that Banach matrix algebra has its unique solution
with ||Z(m)|| <= const H_b. For example assume ||Z||<=2(H_b+C|m|)
on the disk; the integral equation with bounded A,M,C closes
that ball by contraction at sufficiently small |m|. Comparing
the equations on the same m path gives, with constants independent
of volume,
  ||Z_U(m)-Z_flat(m)|| <= const poly(b) δ H_b.
One also has the genuinely RAW contribution difference after
subtracting the initial heat pair:
  ||[Z_U(m)-Z_U(0)]-[Z_flat(m)-Z_flat(0)]||
      <= const |m| poly(b) δ .
To check the latter, subtract the two RHS at each m: A diff O(δ),
linear terms O(δ H_b + ||Z_U−Z_flat||), quadratic terms bounded
by O(δ H_b² + H_b ||Z_U−Z_flat||). Integrate along the same complex
line and use the preceding difference. Repeating the argument
with the fixed finite derivative directions, or Cauchy on
slightly nested chart disks, loses only fixed powers of b.
Multiplying by the actual h² gives the original centered
pair-radius normalization; no additional thermal scalar or
normalization has been charged.

The lifted zero momentum scalar functional on a rooted pair has
bounded norm in this weighted row norm: it sums the second
endpoint with unit phase and applies the fixed finite normalized
spin/color scalar tensor. Thus the same difference estimate
holds for this pre-integration RAW scalar pair read. In
particular the flat v_N^0=-h²e^-2u subtraction does not require
using O(|v|) alone on the regular short raw pair; its variation
is O(|v| poly(b)t) in the literal actual same source.

The uncanceled remainder of the thermal input itself and
the relative thermal comparison are still genuine occupied
source terms. Off good support use the original joined repair
and long-tail prices; this lemma does not establish a uniform
raw derivative closure on a rough field, or the scalar read of
the full selected integrated first component. In particular it
does not establish that the actual full-history scalar fit has
the same sign or epsilon_s rate. Those require the complete
held likelihood, subsequent Wick transfer and fitted read
binding, using the actual numerical emitter.

The exact p=0 statement is on the lifted free convolution symbol:
take the signed AP path lift before the Taylor evaluation. On a
finite torus an admitted AP slot has nonzero temporal momentum,
and a path winding carries its original spin sign. The truncated
short injective chart uses precisely the lifted free coefficient
before a winding, not replacing the finite AP seam. Noninjective
or winding terms remain in the actual tail/flag roster with the
donor length reserve. This is why the exact lifted identity is a
Taylor subtraction and not a proof that a finite physical mode
has no thermal contribution.
