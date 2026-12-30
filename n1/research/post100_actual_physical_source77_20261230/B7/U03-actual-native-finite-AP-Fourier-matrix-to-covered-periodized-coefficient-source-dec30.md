# Actual finite native AP Fourier matrix equals the covered periodized source

Primary Bands (2),(3),(5), §3, Git blob f7332454fb005e30cec2a97a8cb97eaced2631b5.
Companion complete lifted occurrence source final61e60337.
Native slot is `Slot n = Site n × Fin 4 × Fin 3`, where Site n is
the four cyclic Fin n coordinates (actual U01), spin and adjoint color
are kept separately. The native original all-axis AP seam is
`spinSeam x mu = if (coord x mu).val+1=n then -1 else 1`.
For other auxiliary seam choices retain indicators b_mu∈{0,1}.
All actual n here are even ≥2.

For x and k canonical integer representatives componentwise, put
p_k=(2pi k+pi b)/n and F_{kx}=exp(−i p_k·x).
The exact one-dimensional native canonical half-character
h(x)=exp(−i pi x/n) obeys h(x+1 mod n)=
spinSeam(x) exp(−i pi/n) h(x), including the wrap:
at x=n−1 the RHS is −exp(−i pi)=1. Thus the actual native AP
half-twist has precisely the physical seam, not an arbitrary gauge
transform or a projection changing boundary conditions.
Ordinary cyclic Fourier characters on ZMod n then give the
exact transform F and inverse n^{-4} F*, acting on all color and
spin components. Here F* is unnormalized conjugate transpose.
The four-axis separation and single-axis root orthogonality prove
this equality even n small, not a Riemann approximation.

Let the sampled symbol W_k be the actual Bands(3) with full v_M(p_k)
from (2), and at p=0 its original removable −Gamma. In the all-axis
AP case no zero momentum occurs; for auxiliary fully periodic
choose the stated removable value. Inverse and multiplication define
the literal free matrix on native slots
   W^{flat}_{x a c, y d e}
     = delta_{ce} n^{-4} sum_k exp(i p_k·(x−y)) (W_k)_{ad}.
The finite matrix is Hermitian and squares to identity by the
sampled spin identities and exact Fourier inversion.

To identify it with the original *cover then periodize*, use the
actual absolute Fourier coefficients C_f of W(p)=sum_f C_f exp(i f·p)
from Bands §2, with f∈Z⁴. Substitution and absolute exchange with the
finite k sum give the exact coefficient
   delta_{ce} sum_{f : f+x−y ∈ nZ⁴}
       (-1)^{b·(f+x−y)/n} (C_f)_{ad}.
Indeed the ordinary character sum vanishes unless n divides every
component of f+x−y; then the half phase is exactly the displayed sign.
This is the original finite physical endpoint sum with *all* lifted
paths retained: for each f from x to y attach the genuine 24
coordinate-order occurrences (factor1/24), and at flat link their sum
is one coefficient times the true winding/seam character. No principal
Fourier alias, nonzero winding or duplicate path occurrence discarded.
The equality thus identifies the numerical matrix hflat in earlier
strict native Band source, rather than assuming a fitted matrix
involution. A finite cut of the lifted Fourier occurrence list does
NOT preserve that hflat; use the full absolute infinite source.

The exact symbol algebra and four-axis Fourier inverse/half-character
are separately strict finite Lean sources; the absolute periodized
coefficient identification above is mathematical using the original
analytic strip, not a claimed strict Lean theorem of all infinite
Fourier coefficients. At M=1 the original interacting Wilson gap
branch still separate. At M>1 the actual covariantized weak field
uses lifted source and native grouped defect final61e60337,
not merely an arbitrary matrix with the same flat numerical value.
No all-history or score claim.
