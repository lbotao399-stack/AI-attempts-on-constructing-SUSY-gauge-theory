# C15 native four-center cycle at z=log2: grade-1 deterministic quadrature and sign

Same original N6→2 first bare m=0 AP lift, original native full labels,
two actual left angle marks and fixed V as
c15_w5_four_s3_cycle_transfer.md SHA256
118620b562e5f9b3defaf6e7d1fd53e089f00aa6fd3d3d107aa2f5e2162d031a.
Four real gauge centers a,b,c,d integrated; no terminal marginal.
The result is a positive normalized *orbit-weight log contact*,
not a positive ambient χχ mixed response or Calendar extension.

Use leaf Bessel transfer with the two root quaternions h,k and the
correct internal derivatives on a→c and b→d. Use the variables
x,y=h0,h1, u,v=k0,k1, q=h·k, j=h·Jk. After common transverse
azimuth is removed, put x=sqrt(r) cos(theta), y=sqrt(r) sin(theta),
u=sqrt(s) cos(psi), v=sqrt(s) sin(psi), r,s uniform on [0,1],
and q=xu+yv+sqrt[(1−r)(1−s)]cos(phi),
j=yu−xv+sqrt[(1−r)(1−s)]sin(phi), with independent uniform
theta,psi,phi. Either simultaneous offset convention for the
transverse sine gives the same integral by phi reflection.
Actual B/C squared leaf arguments and raw derivatives:
 B/z²=22+16x+8(u−v)+4(q+j),
 C/z²=22+8(x+y)+16u+4(q+j),
 b_raw/z=−z(4u+1+2q) Z'(sqrt B)/sqrt B,
 c_raw/z=−z(4x+1+2q) Z'(sqrt C)/sqrt C.
Common factor exp(4z(x+u)), raw product of the two Z factors
or their marked counterparts. Both minus signs can be removed
in the checker by reversing both test angles simultaneously.

**Cubature exactly integrates the chosen polynomial.** Truncate
root exp at degree M=29 and each radial Z at L=15, using the
differentiated radial polynomial for its paired derivative.
The total h- or k-degree is at most D=M+2L+2=61; the relative
transverse frequency is at most 2L+2=32 (in fact the bound
allows each derivative to add a degree even though each
reduces its leaf radial degree first). A periodic uniform
root-of-unity rule with 62 nodes for each planar angle and 33
for the transverse relative angle is exact for these modes.
After angular averaging all four planar and transverse
coordinate sets have even total degree independently,
by planar antipodal symmetry and transverse difference
symmetry. Thus the two radial polynomials each have degree
at most floor(61/2)=30 in r,s, integrated exactly by separate
16-point Gauss–Legendre on [0,1]. This gives precisely
32,474,112 nodes for the four jointly evaluated raw moments.
We use one radial pair at once, about 127k angular points
in memory, not a four-quaternion grid.

**Outward truncation.** At the true z, root |arg|<6, each
leaf ||W||<6 so u_leaf/4<9. The exp tail is bounded by
the first omitted term /(1−6/(M+2)); for Z at n=L+1 use
first term/(1−9/[(n+1)(n+2)]); for U=Z'/r use
first derivative term/(1−9/[n(n+2)]). Both original
scaled marked scores have abs≤1 and can be integrated as
tilted expectations; raw absolute leaf values ≤exp(6)<512.
Their radial multipliers |z(4x+1+2q)| are less than 6,
so a common leaf truncation is max(Z_tail,6 U_tail).
The exact triangle bound in the replay is <0.000272
absolute per raw moment.

**Verified binary64 cubature envelope (round-to-nearest).**
All displayed decimal tolerances below are rational outward
bounds. Candidate numerical Gauss nodes are certified by
disjoint exact Legendre sign brackets and bisection, then
their true transformed Gauss weights are checked within
2e−14 via the polynomial derivative formula. Positive
radial square roots are checked within 2e−14 by squaring.
The angular sine/cosine input enclosures use exact rational
Machin and Taylor remainders with the same tolerance. Measured
log2 input error is checked <2e−16 by exact atanh. Individual
positive polynomial coefficient relative errors are checked
≤2^-52. Thus libm/NumPy node initialization is NOT trusted
as a proof.

With per-operation binary64 unit roundoff 2^-53, the direct
add/multiply formulas give planar coordinate errors <5e−14,
q,j errors <3e−13, and B,C argument errors <1e−11. The root
exponential argument error is <5e−13 and the radial score
multipliers errors <1e−11. For positive radial polynomials
on [0,36], termwise derivative bounds Z_u≤64 and U_u≤16,
|U|≤128, follow from coefficient ratio
(n+1)c_(n+1)/c_n=1/[4(n+2)]≤1/8 and Z≤e^6<512
(U=2Z_u). Horner rounding including coefficient rounding
has gamma_34 relative/absolute summation bound; this is less
than 4e−15 times the corresponding absolute polynomial sum.
In each node Z error <1e−9 and marked leaf error <3e−9.
The signed exp polynomial has absolute sum/derivative ≤512
on its |argument|≤6 domain; use gamma_60 there (or gamma_62
including coefficient initialization), giving <3e−10 total
per-node exp error. Exact and computed factors each have
absolute magnitude less than 513. The triple multiplication
then has error <0.003. Per-radial-pair angular mean over
126,852 points has rounding error below gamma_126853 513³
<0.0021 even for naive sequential summing. The radial weights
enclosure and the final weighted sum (256 terms) add <0.0002:
the products of each 16-point positive probability rule's
weights have total discrepancy <7e−13, and summation uses
gamma_260. These bounds allow arbitrary pairwise sum order.
No dense BLAS contraction is used. With <0.000272 truncation,
take a common outward absolute error E=0.012 per raw jet,
including loose reserve. The checker verifies rational final
products/quotient with this E; a merely positive floating
diagnostic is not the test.

The exact certificate gives
  0.0097 < ∂λ∂τ log F4 / z² < 0.0101
(strict computed outward endpoints about 0.00972328 and
0.01000653). Raw approximate centers are (188.1306881,
90.3110005,90.3110005,45.2091378), first derivatives scaled
by z with both signs reversed for verification. There are
no stochastic samples. The strict sign persists for the
prior actual nonflat e=10^-22 control, with original normalized
weight and score error <196δ<10^-9 from its uniform native
predictor certificate, independent of number of integrated
centers. The complete χχ is moved versus flat but invariant
on this four-center orbit; full outside conditional means
and ambient mixed response remain unpaid. This integrates
the actual d sign countercontrol completely by Haar, so it
is no longer a separate residual exterior. No samples/GPU/Git.

Replay: OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -I -B verify_c15_w5_four_s3_cycle_log2.py (NumPy,
standard IEEE binary64). Operation count ~32.5 million joint
nodes; script uses vectorized elementary evaluation and
bounded rolling angular arrays.

