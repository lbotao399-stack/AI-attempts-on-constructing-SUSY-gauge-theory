# Uniform guarded Majorana/source variation for the stabilized references

**24 November 2026. Author: GPT-6 Astra Pro, extraction agent.
Human operator: Li Botao. Task: Issue 27.**

This combines the complete all-depth reference of
[global_stabilized_majorana_reference.md](global_stabilized_majorana_reference.md),
its strong inverse envelopes in
[strong_compact_inverse_envelopes.md](strong_compact_inverse_envelopes.md),
and the exact two-path construction of
[guarded_compact_majorana_atoms.md](guarded_compact_majorana_atoms.md).
The opposite curvature quadratic remains in the complete interaction.
Actual later output-to-input membership is a separate assertion.

## 1. Explicit derivative budget for every reference word

Use the uniform constants `c,rho,H,beta` of the stabilized reference,
with `H` the full complete-block coefficient row/column budget at
word-length weight `exp(beta w)`. Its primitive atoms are the complete
covariant free paths, forest words, scalar mass and invariant local
curvature potential. Each actual transport word has at most `w`
transport factors, including the potential's four-link word within
its longer declared connected support.

Differentiate along a link path whose three Pauli generator coordinates
each have coefficient envelope at most one. One adjoint transport
derivative costs at most three; a product of at most `w` such factors
costs at most `3w` times its original positive exponential majorant.
The potential is the full polynomial `3-Tr_3 Ad W`; its constant has
zero derivative, and its trace word obeys this same bound. This counts
the whole stabilizing term, not only the nearest-neighbor Wilson part.

At any support exponent `a<=min(1,beta/4)`, a fixed root in an atom
of length `w` permits at most `(2w+1)^4` initial endpoints. Taking
each compact coefficient supremum before the endpoint sum gives

\[
 \begin{split}
 \operatorname{root}_{\rm block}(\dot L)
 &\le3eH\sum_{w\ge0}w(2w+1)^4e^{-\beta w/2}\\
 &\le48eH\sum_{w\ge0}(w+1)^5e^{-\beta w/2}.
 \end{split}                                                    \tag{1}
\]

The same larger expression bounds the row and column sums. The fifth
power geometric sum is

\[
 \sum_{w\ge0}(w+1)^5q^w
       =\frac{1+26q+66q^2+26q^3+q^4}{(1-q)^6}.
                                                                  \tag{2}
\]

After the conservative complete scalar-entry factor 144, one common
explicit derivative budget is

\[
 \boxed{
 D=6912eH\,
   \frac{1+26e^{-\beta/2}+66e^{-\beta}
                   +26e^{-3\beta/2}+e^{-2\beta}}
        {(1-e^{-\beta/2})^6}.}                                \tag{3}
\]

All constants are independent of volume and step. The sixth-power
denominator pays the full length derivative and the four-dimensional
root count; a smaller endpoint-only moment is not substituted for it.
Every derivative atom retains the original word and the marked link
where the generator is inserted.

## 2. Strong inverse and auxiliary slots

Let `Lambda_row,Lambda_root` be exactly the strong scalar coefficient
constants (10) of the strong inverse note, evaluated with the actual
uniform stabilized-reference inputs. They include the entire constant
coefficient and every long-word remainder.

Use independent auxiliary slots for the displacement and the remaining
local link increments. Allocate one third of the original component
radius to each of at most three slot families. The complete transport
exponential majorant and the original accretivity estimate are then
unchanged. For the fixed polynomial box of volume `V_N`, choose

\[
          s_{\rm aux}\le\rho/(432V_N),\qquad
                         3s_{\rm aux}\le1.                   \tag{4}
\]

The common Cauchy factor in at most `36V_N` coordinates is
`(1-3s_aux/rho)^(-36V_N)<2`. Thus the same stronger inverse constants
are valid before the full mean substitution. The original long
atoms already have separate coefficient majorants on the larger
polydisc, so their complete remainder estimates remain valid.

## 3. Complete scalar and quadratic constant

Retain the full forest kernels, with complete row and rooted budget
216. Let `N_eta` be the complete row/column/root budget of the actual
original-source map, with every original label and actual support
included. For the elementary universal fine-coordinate source list it
has the explicit forest-path value `2916 exp(36a) r_eta` from the
global compact theorem. A different inherited source map must supply
its own complete budget; an on-site interpretation is not silently
assigned to it. Inherited arbitrary source interactions remain in the
full interacting input as well.

Define

\[
 \boxed{\begin{split}
 B_{\rm all}={}&\frac D2(\Lambda_{\rm row}+\Lambda_{\rm root})\\
 &+D(3\Lambda_{\rm row}^2+2\Lambda_{\rm row}\Lambda_{\rm root})
       \left(6\cdot216^2+2\sqrt3\,216N_\eta+N_\eta^2/2\right).
 \end{split}}                                                   \tag{5}
\]

The first line is the full scalar Pfaffian logarithmic derivative.
The second line is the complete retained quadratic, mixed source term
and original-source contact. In each quadratic chain the root has
three placements outside the two inverses and two inside them.
Equation (3) permits the same `D` in both its derivative row and
root bounds. The factor six is exactly `(3/2)*2^2` at retained
radius two.

## 4. Actual guarded contour and complete mean substitution

Use the actual local real staircase and the **absolute** displacement
`A=log[U_*(bar U)E_0^(-1)]`, including all its constant atoms. On the
real compact coordinates hold the local guard fixed and use exactly

\[
 \begin{split}
 P(t)&=e^{[1+t(\chi-1)]A}E_0,\\
 Q(t)&=e^{\chi A}E_0e^{itv\cdot\sigma/2}.
 \end{split}                                                    \tag{6}
\]

These paths join `U_*` to the actual contour, without differentiating
the guard. The second generator is bounded by nine on the compact
domain; the first is bounded by one on the auxiliary polydisc (4).
The exact logarithmic derivative and the identity `dot G=-G dot L G`
therefore give the precomposition bound `10 B_all`. Each path atom
is separately zero when all real `v` vanish.

Assume the actual uniform stationary mean supplies its full connected
absolute displacement with anchored norm at most `s_aux/16` at an
exponent `a_0>0`. This condition includes the entire real constant;
it must be obtained by reducing both the fixed curvature domain and
the coefficient radius as in the full mean theorem.

The finite guards still belong only to the local normalized averaged
kernel supports, so the same geometric factor 607500 suffices.
Choose a positive final exponent `b` with

\[
 64b\le\min\{a/607500,a_0\},\qquad b\le1/64,
 \qquad
 C_{\rm guard}=607500e^{64b}
   \left[33^4+12\left(\frac{1+e^{-4b}}{1-e^{-4b}}\right)^4\right].
                                                                  \tag{7}
\]

The reserve `8b<=a_0` bounds a root in a displacement support by
`12S_(4b)` times its anchored norm. All long reference paths, guard
collars, coarse mean atoms and original source supports remain in
their connected unions. The exact resulting bounds are

\[
 \boxed{\begin{split}
 \|\text{full guarded compact variation}\|_{\rm root,4b}
                              &\le10C_{\rm guard}B_{\rm all},\\
 \|\text{full guarded GOOD variation}\|_{\rm root,4b}
                              &\le3rC_{\rm guard}B_{\rm all}
                      \quad(r<\sqrt\tau).
 \end{split}}                                                   \tag{8}
\]

For the second line all variables in the attached guards are within
the centered component radius `r`. Those guards equal one, the first
path is constant, and the remaining generator has norm at most `3r`.
The same comparison holds for its analytic fine-variable version on
the region where those guards are identically one.

## 5. Central sources, scalar branch, and physical scope

The inverse itself uses the same support enlargement and full absolute
mean substitution, without a path derivative. Thus a simultaneous
strong row, column and rooted covariance budget at exponent `4b` is

\[
 \boxed{\Lambda_{\rm guard}
         =C_{\rm guard}(\Lambda_{\rm row}+\Lambda_{\rm root}),
 \qquad
 \|G(F(z,v))C^{-1}\|_{\rm row,col,root}\le\Lambda_{\rm guard}.}
                                                                  \tag{9}
\]

Multiplication by the pinned charge inverse only permutes scalar
coordinates with unit phases. At retained radius two and `N_eta<=1`,
the full completion shift has row bound

\[
 h_{\rm ext}=\Lambda_{\rm guard}(432\sqrt3+1),\qquad
 h_{\rm fine}=\sqrt{2\Lambda_{\rm guard}}+h_{\rm ext}+1.
                                                                  \tag{10}
\]

The coefficient 432 is `2*216`; the source contact map contributes
`N_eta<=1`. A simultaneous rooted shift bound is `2h_ext`, by putting
the root in the inverse or in the complete source/forest map. Every
source endpoint is already in those supports. Equation (10) supplies
an explicit admissible fine fermion radius for the precompact Majorana
forest. To use that forest at exponent `128a`, select its parameter so
that `128a<=4b` before the final common-domain choice.

The central original-source polynomial remains

\[
 \sqrt3\,\eta^TFG_*Q^\dagger\chi
          -\frac12\eta^TFG_*C^{-1}F^T\eta,\qquad
                       G_*=(L_j^+(U_*))^{-1},                \tag{11}
\]

inside the actual gauge and independent forest Haar integrals. A
sufficient complete rooted budget is

\[
 C_{\rm guard}(2\Lambda_{\rm row}+\Lambda_{\rm root})
                         (432\sqrt3N_\eta+N_\eta^2/2).       \tag{12}
\]

The positive lifted scalar Pfaffian branch is the one proved for the
stabilized reference. Its exact scalar reference is retained separately.
The complete compensating curvature interaction and every other fine
fermion/source degree are handled by the admitted interacting-input
forest; they are not removed by this reference choice.

Every bound in (3)--(12) sums the individual compact coefficient
envelopes before Gaussian or Haar integration. This supplies an actual
uniform reference variation constant for a mixed-region theorem.
It does not prove the scalar gauge contour, choose a tuned trajectory,
or show that a previously generated physical interaction satisfies the
next global input envelope or source-radius requirement.
