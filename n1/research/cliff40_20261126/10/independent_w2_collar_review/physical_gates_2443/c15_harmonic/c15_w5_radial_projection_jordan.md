# C15 native separator radial projection with guaranteed signed raw remainder

Original fixed output, four-center native a,b,c,d cycle with two retained
distinct internal angle marks, first bare N6→2 AP χχ and z=log2
finite diagnostic as c15_w5_four_s3_cycle_transfer.md
118620b562e5f9b3defaf6e7d1fd53e089f00aa6fd3d3d107aa2f5e2162d031a.
Exact gauge-fixed Haar section and signed conventions:
c15_w5_outer_forest_certificate.md
6f9ce6e2194cba1218cc683d931e8a5ca3d864d98233b6be528abd8733f5f919;
c15_w5_signed_ambient_jordan_gate.md
da9e6a2571ee402dca59d06da987dbda8fb2e39468f0e9bdd699c78748c2a921.
Use original October Block.lean b5b53828c5fb3fe94e1a69a4b0a24625371290ad
and History.lean 33365810cb4e12dac569e2e3b8d5436268614c0f at native
pin 3456e5e75cf8d4cd558955a5c7638fba2d68f464.

**Radial projection rather than orbit masks.** At arbitrary true fixed
fine section, native complete tag, and separator root gauges h,k,
integrate both original leaf Haar gauges. For leaf j, W_j is its
true 4-vector affine in h,k with the original oriented matrices.
Let ell_j=∂_(its mark) W_j/z, a unit vector affine in the
appropriate root gauge, retaining the actual edge's orientation.
The scaled first raw mark is
Y_j=2 Z_u(||W_j||²)(W_j·ell_j), Z_j=Z(||W_j||²),
where Z(u)=Σ_{n≥0}u^n/[4^n n!(n+1)!], u=||W_j||².
The common four plain jets are
 (Z_b Z_c, Z_b Y_c, Y_b Z_c, Y_b Y_c).
For the other four jets multiply by the exact original h/source
(denote the complete χχ mark by H_chi to avoid confusing it with
root gauge h). No independent root normalization or score
surrogate is introduced. Keep the remaining prefactor, Wilson,
Pf, origin tag, all fixed outputs and root exponentials.

Replace only each Z by its positive degree-L radial polynomial
and Y by the derivative of that SAME polynomial, not an independent
score fit. This is an actual analytic projection onto finite
separator polynomials without moving any cutoffs. At fixed
true separator root gauges each leaf touches eight original
native labels, so ||W_j||≤8 log2<6 uniformly even for a
genuinely curved fine field, arbitrary supported native tag,
and full actual non-planar matrix pair. Thus with x=u/4≤9
and m=L+1,
   T0 = 9^m/[m!(m+1)!] /(1−9/[(m+1)(m+2)]),
   T1 = [2m 9^(m−1)/(4 m!(m+1)!)] /(1−9/[m(m+2)])
bound the tails of Z and 2Z_u respectively. Let
ε_L=max(T0,6T1). Then |Z−Z_L|,|Y−Y_L|≤ε_L ≤ε_L Z.
Also |Y_L|≤|Y|≤Z: the derivative's radial coefficients
are nonnegative and all directional sign comes from the one
factor W·ell, while true Haar score magnitude is at most 1.
The four scaled raw product errors are therefore each
≤2 ε_L Z_b Z_c at every actual root/field/tag. There
is no need of a favorable slab or positive shifted mark.

**True signed Jordan budget.** Let ρ be the remaining real signed
origin prefactor, gauge-invariant in the two eliminated leaves,
and define A_±=∫ρ_± Z_b Z_c including the entire retained roots,
fine variables and native label sum. These are the actual
unmasked Jordan channels after exact leaf integration, not
unweighted Haar volumes, nor a statement that the future
signed body is this original positive first lift.
All four normalized-score raw errors are ≤2ε_L(A_++A_−).
For the four marked jets multiply by an independently proved
uniform |H_chi|≤G (G=36 for actual m=0 trace; no such transfer
to a later signed body without proof). The positive zero
product error has one-sided structure:
  D_L−2ε_L A_- ≤ D_exact ≤ D_L+2ε_L A_+ .
In particular D_L>2ε_L A_- is sufficient to certify a
strictly positive D under this projection error only
(and a separately tracked outer integration/tail error must
still be paid). For the full mixed quotient, place these
absolute intervals into the same known 8-jet numerator,
never replace with an absolute-law ratio.
Projection grade L=12 gives 2ε_L<4.3·10^-8 of TRUE Jordan
mass; grade 10 <1.29·10^-5, grade 13 <1.952·10^-9.
This guarantees a deterministic relative-to-TV truncation
piece, NOT a small relative-to-signed-D bound. If
(A_++A_−)/|D| is large, amplification remains. Unresolved
true fine classes and signed complement Jordan budgets
must be added separately, not treated as projection noise.

**Finite contraction and honest size.** Keep true independent
root exterior tilts exp(P_a·h), exp(P_d·k) exactly. Their
polynomial moment functional can be evaluated using derivatives
of the same 4D radial Z(P), instead of Taylor-expanding root
weights or doing deterministic Haar quadrature on extra variables.
For one retained root and one leaf, the radial polynomial and
score term have degree ≤2L per root, even when W includes
arbitrary native M. At L=12, at most 5525 independent real
S³ harmonic modes (20,475 raw degree≤24 monomials) is a
finite analytic contraction. For the true two-root two-leaf
cycle, each leaf contributes degree ≤2L per root and their
product ≤4L. At L=12, each root has at most
Σ_{j=0}^{48}(j+1)^2=40,425 modes (270,725 raw monomials);
dense tensor of two roots would use 1,634,180,625 mode
pairs, even before separate jets. No claim of materializing
that dense tensor or unrestricted CPU feasibility. The
structure allows streaming rank-factored leaf products and
then moment contractions, or a provable secondary sparse
character projection; one must record that secondary error.
The previously achieved special scalar planar cycle replay
exploited extra symmetry, not generic field dimension.

The exact verifier checks true conditional leaf evaluation
at the actual flat h=k=I, W_b=z(7e0+e1), ell_b=−e0:
the signed directional mean lies between −0.708 and −0.706
using the same L=12 radial enclosure. It also checks exact
truncation inequalities, basis count and budget. Generic
uniform guarantees above hold on the actual nonflat
domain by the pointwise bound 8z, not by pretending the
native projected connector is its flat representative.
This is feasibility of a smaller analytic factor and
its complete h-weighted signed remainder, not a numerical
unconditional original χχ contact or proof of whole-law
signed normalization. No sampling, GPU, Git or Calendar.

