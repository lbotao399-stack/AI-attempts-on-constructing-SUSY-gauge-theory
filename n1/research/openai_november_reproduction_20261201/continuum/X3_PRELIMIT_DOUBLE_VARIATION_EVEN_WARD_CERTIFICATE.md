# Prelimit double-variation Gram test on one even source

An alternative to a preselected magnetic-propagation lower. This uses
the actual finite AP algebra and its exact gauge/Berezin Ward identity;
it does **not** assume a reconstructed supercharge. It can supply only
a first nonzero odd continuum witness, not the full X3/X5/X6 gates.

Original inputs:
[actual full Wilson action, variation (15)–(20), finite Ward](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/stage30_20261124/wilson/ward/current_and_ward.md);
[native ordered coherent AP reflection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/67167043b2f05b73e0702288bc2166124b533887/n1/research/openai_november_reproduction_20261201/finite_interfaces/original_graded_clover_reflection.md).
All pairings below use the same physical \(Z_N\), including every
literal contact. The admitted pairings are positive-time whole
histories; no time-zero fermionic pin is used as a norm.

## 1. Direct finite identities with reflected order

Choose one even gauge-invariant positive-time history \(F\) at each
cutoff, e.g. a compactly smeared original spatial curvature scalar.
Include its declared physical renormalization and actual
subtractions in F. Let d and e be the actual left odd derivations
of the field algebra given by the pinned link and gluino
variations (15), with separate dimensionally calibrated spinor
test profiles for the desired \(q_\alpha,q_\alpha^\sharp\).
Use antiperiodic profiles, supported about F in the positive
half. The complete supports of each varied link/plaquette
stencil (not just the base site of its profile) and of all
marked coefficients must remain separated from their reflected
ones and from both cuts. This is a fixed guard condition.
The two profiles are candidate conjugate continuum charge
parameters; no equality of d and e as Hilbert adjoints is
assumed at finite cutoff.

For an antilinear, order-reversing coherent reflection \(\Theta\),
the literal reflected *left* derivation is
\[
     \mathcal R(d)X=(-1)^{|X|}\,\Theta\,d\,\Theta X
\]
on homogeneous X. The parity factor is required: conjugating a
left odd derivation by an ungraded order reversal gives the right
odd Leibniz rule. Multiplying by the parity factor restores the
left one. This formula uses the pinned involution on coherent
rows, including AP seam transports. Define two honest odd
derivations of the finite algebra \(D=\mathcal R(d)-e\) and
\(\widetilde D=\mathcal R(e)-d\). The two terms of each act
on disjoint positive and reflected stencil supports when
hitting the two chosen histories. The finite integration by
parts for an odd tangent derivation L on the original compact
Haar/Grassmann field algebra is
\[
         \omega(LX)=\omega(B_L X),
   \qquad B_L=L S_{\rm total}-\operatorname{div}_{H,B}L ,
 \tag{1}
\]
where divergence is for the finite Haar/Berezin volume
convention. This follows by differentiating
\(e^{-S_{\rm total}}X\) with the left rule and integration of
a total derivative. It is polynomial before the gauge
integral and applies even if the physical Pfaffian vanishes
on some fields. For the bare \(Q_\xi\) variation the
divergence is zero by (16); formula (1) includes it
explicitly for a reflected/glued or improved representation.
The unreflected variation \(L S_{\rm total}\) is exactly
(18) or (20), including the Wilson defect, full Bianchi and
product/force remainder, and point-split cubic gluino term.
The exact profile variations at slab edges stay in (20)
after the actual finite summation by parts. If a different
profile crosses the AP seam, the continued derivative there
is also retained. No graded cyclicity of a thermal
supertrace is used.

Write \((X,Y)=\omega((\Theta X)Y)\) for the authentic AP
reflected form. Since F is even and \(G\) is a genuine
guarded positive-time test, the order convention gives
\[
        (dF,G)-(F,eG)=\omega(B_D\,\Theta F\,G),
\quad
        (eF,G)-(F,dG)=\omega(B_{\widetilde D}\,\Theta F\,G).
 \tag{2}
\]
Indeed \(D(\Theta F G)=(\Theta dF)G-(\Theta F)eG\);
both omitted actions are strictly unsupported. Apply
(2) with \(G=dF\) or \(eF\) respectively. Then the exact
double variation identity is
\[
 \|dF\|_{\rm AP}^2+\|eF\|_{\rm AP}^2
 =\Re (F,\{d,e\}F)
   +\Re\omega(B_D\,\Theta F\,dF
                  +B_{\widetilde D}\,\Theta F\,eF).
 \tag{3}
\]
The real parts on the right just make its real left side
manifest. There is a useful fully even, equivalent
calculation of the last line. Apply (1) with L=d to
\(B_D\Theta F F\), and with L=e to the second term.
The exact ordering gives
\[
 \begin{split}
 \omega(B_D\Theta F\,dF)
     &=\omega((d B_D-B_d B_D)\Theta F F),\\
 \omega(B_{\widetilde D}\Theta F\,eF)
     &=\omega((e B_{\widetilde D}-B_e B_{\widetilde D})
                                                      \Theta F F).
 \end{split}                                                   \tag{4}
\]
In particular the derivative-on-defect term cannot be dropped
even after the first Ward row is small. The products are two
ordered native insertions with their full degenerate limit,
not products of normalized scalar expectations.

## 2. Exact objects to compute, including collision and action terms

For the supplied transformations \(dU=v_d U\) and \(eU=v_eU\),
the finite gauge part of their even anticommutator is
\[
          \{d,e\}U =
        (d v_e+e v_d-v_e v_d-v_d v_e)\,U .
 \tag{5}
\]
In each \(d v_e\) insert the full variation of its two gluino
endpoints and of its adjoint transporter. This includes
the gauge-dependent coefficients of F, not just a constant
spin variation. The rest of \(\{d,e\}F\) is obtained by
literal action on that F, including its subtractions.
Equation (5) is not asserted to equal a lattice translation.
A gauge transformation component annihilates a gauge-
invariant F only if the computed component really has that
form. At the cutoff use a proposed translation
\(D_{a,\tau}F=(F-\mathcal T_{\lfloor\tau/a\rfloor}F)/\tau\)
on the **whole** even history, with the same physical
normalization and the shift convention that will become
\(1-e^{-\tau H}\) in the selected vacuum. All shifted tests
remain in positive time. Any remaining even term is an
actual algebra defect to be tested, not an assumed EOM
or OPE simplification.

For a purely gauge F, \(\{d,e\}F\) has at most degree two
in the gluino. Each \(B_L\) here has degrees one and
three, so (4) requires original even source degrees at
most six, including lower degrees. The \(dB_D\) term
differentiates the actual local fields and both ordered
gauge forces/seam and cutoff profiles; when source
supports coincide with the Ward insertion, this is the
forced local contact. Complete original coherent
collision rows are combined before taking or reflecting
any finite mark. Localizing charge profiles additionally
gives the slab-edge current terms already present in
(20), not new vanishing terms. The product
\(B_d B_D\) is a literal finite ordered polynomial even
on overlap and may have a singular continuum OPE.
If a claimed renormalized identity subtracts local
counterterms, every such term must be exhibited in the
same even combination after renormalization. One cannot
subtract the whole double insertion or declare a contact
irrelevant by requiring \(\Theta F\) and F are disjoint;
the Ward insertions themselves may overlap inside a half.

A renormalized/improved charge action that is not itself
represented by the chosen finite derivation, for example
\(W=dF+C_F\), has its additional mixed Gram terms
\(2\Re(dF,C_F)+\|C_F\|^2\) in (3), and similarly for e.
Such terms must be kept or proved to be genuinely part
of a redefined finite derivation with the exact defect
in (1). No assumption of a protected mixing coefficient
or omitted temporal electric leaf is made.

## 3. A genuinely smaller first witness test, not a continuum theorem

Let \(F_{a,L}\) be one fixed physically normalized even
history on the **same** admissible gauge/mass/wave
trajectory and the common fixed-period \(L\) hierarchy.
Seek a nontrivial even time-translation form in a selected
vacuum sector after the ordered cutoff and volume limits.
At finite AP period no vacuum condition is asserted.
Suppose for small fixed \(\tau>0\) the original even
difference pairing above has an ordered limit
\(D_F(\tau)>0\) and
\(\lim_{\tau\downarrow0}D_F(\tau)=D_F>0\).
This can be the energy form of a positive-time smoothed
non-time-invariant even vector, if the same reconstruction
furnishes it. Suppose also that the four actual odd
candidate descendants (d,e for each two-component spin
label) have joint finite-source convergence on tested
Gram entries after their declared subtractions, or at
least uniformly bounded diagonals and a common cluster
point in the ambient OS construction under consideration.

Define the **one aggregate signed even residual**, for
this F and summed spin pair, to be:
the real pairing of
\(\sum_\alpha\{d_\alpha,e_\alpha\}F-4D_{a,\tau}F\)
with F, plus the real combined even source in (4) in each
spin component, plus any genuine improvement terms
just specified. The coefficient 4 uses
\(\{Q_\alpha,Q^\dagger_{\dot\beta}\}=2\delta H+
2\sigma^iP_i\): the trace over spin cancels spatial
translations. No reconstructed Q is needed to define any
finite quantity in this residual; all are derivatives or
ordered pure gauge/fermion polynomials on the same
original cutoff. The sufficient **hard estimate** is
that the lower limit of this aggregate residual exceeds
\(-4D_F\) in the ordered limits \(a\downarrow0\) at
fixed \(L,\tau\), then \(L\to\infty\) in the chosen
vacuum sector, then \(\tau\downarrow0\). The usual
desired result is convergence to zero. One-sided control
of the complete residual suffices; its individual
monomials may be extensive or cancel.

By (3), this yields a strictly positive sum of
limiting odd descendant Gram diagonals or a positive
diagonal on a common admitted cluster point. If
convergence of the four mixed source tests is only
known along such a subsequence, say so; a nonzero
number alone does not construct the whole continuum
odd Hilbert space. This relaxes the demand for
a preselected protected magnetic witness. It does
**not** weaken all of X3 or establish an easier theorem
automatically: it replaces a direct separated odd
lower by an even-sector lower plus a complete
double-Ward/translation residual, a condition not
implied by either a single Ward mass fit or a
nonzero odd state. In particular the proof of source
convergence and reconstructible domains is still
required for the full goal.

On the actual leading-coefficient screened trajectory
all such native supported odd Gram entries would vanish,
by the whole-core theorem. Thus if the same even
translation form is nonzero there, the exact residual
must cancel it rather than vanish. This provides a
concrete falsifiability check for any proposed prelimit
Ward implementation. It does not prove the hard
residual on the truly critical candidate, and no score
is changed.
