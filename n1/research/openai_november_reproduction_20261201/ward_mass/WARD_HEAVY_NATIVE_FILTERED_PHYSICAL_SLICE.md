# Original physical slice event on the filtered Ward source

Keep the exact two-step marks from stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md, §4, and the native rectangular trace input. Each mark uses one slice on either side of its center, retaining both electric half-clovers, spatial parts, coherent adjoint and original fermionic ordering. Fix the spatial period \(n=36\), \(m,\beta=4\log36\), and source center 2 and sink center 14. The unmarked short arc has boundaries 3 to 13 and length 10; the unmarked long arc from 15 to 1 around the seam has length 22. Source strips are away from the AP seam. All quantities below are in the original full AP physical trace with Gauss/holonomy Haar projection and one common vacuum denominator \(Z_{36}\).

## Actual placement

Use \(V_Y=T^5 B_Y T^{11}/\sqrt{Z_{36}}\), \(W_Y=V_Y(T/L)^d\), \(d\) a positive integer, \(L\ge\|T\|\), suppressing common spatial-sum and spin conventions. The overlap \(C=W^\dagger V\) is the unmasked \(36+d\) rectangular trace. The padded \(B=W^\dagger W\) is unmasked on \(36+2d\). Its **physical gauge effect** \(D=W^\dagger E W\) takes the following exact form:
\[
 D_{XY}=\frac{\operatorname{Tr}_{\rm phys}
              (T^{11+d} P T^{11+d} B_X^\dagger T^{10} B_Y)}
              {Z_{36}L^{2d}}.
\]
Here \(P\) acts by multiplication by a bounded nonnegative spatial-link gauge invariant at the actual long midpoint, **slice \(26+d\)** of the \(36+2d\) rectangle. This is the exact scalar multiplier in the original gauge integral, not an angular projection, signed temporal convolution, cofactor-dependent weight, or pointwise gauge conditioning. \(P\) commutes with the spatial multiplication-plus-Fock factor and Gauss. Its insertion supplies the form \(\langle W_XP^{1/2},W_YP^{1/2}\rangle_{\rm HS}\); using \(I-P\) instead gives \(B-D\), so \(0\preceq D\preceq B\) even though individual oriented cofactor integrands are signed. The omitted native \(J=V^\dagger EV\) uses the same physical scalar multiplier at slice 26 of the unpadded rectangle. It is not necessary to measure \(J\) in the certification protocol. A short-leg variant keeps the long arc 22 and uses centers 2 and \(14+2d\) for \(D\), with slice effect at **\(8+d\)**.

The geometric choices \(36+j\) affect only temporal size; do not change the spatial lattice or \(\beta\), rescale the source, set temporal links to identity without Gauss projection, or rebuild the strip at a new default \(t=N_t/3\). If normalized readings are supplied at their own circumference, restore \(Z_{36+j}/(Z_{36}L^j)\) in \(C,B,D\). The bounded physical effect depends only on the selected actual spatial slice; if an event includes temporal faces or fields on both sides of the cut, no multiplication or positivity follows without a separate exact block proof.

## A gauge bad event with polynomial certification

Use a specified finite set \(\mathcal P\) of spatial plaquettes at that slice, \(q_p=(1-\frac12\operatorname{Tr}_{\bf2}U_p)/2\in[0,1]\), and \(P_{\rm bad}=\mathbf1_{\max_{p\in\mathcal P} q_p\ge r}\), \(0<r<1\). The trace is original compact gauge/Fock. To avoid numerical decisions at the jump, choose \(0<\Delta<\min(r,1-r)\) and a positive integer \(k\). Define \(p^+(q)\) and \(p^-(q)\) as binomial tail polynomials
\[
 p^\pm(q)=\sum_{h\ge c_\pm}\binom{k}{h}q^h(1-q)^{k-h},
 \quad c_+=\lceil k(r-\Delta)\rceil,\qquad c_-=\lceil k(r+\Delta)\rceil .
\]
These are probabilities, hence nonnegative monotone contractions of \(q\). Set \(P^\pm=1-\prod_{p\in\mathcal P}(1-p^\pm(q_p))\). At a bad point \(P^+\ge p^+(r)\); at a good point \(P^-\le|\mathcal P|p^-(r)\) by the elementary union bound. Consequently
\[
 P^- -|\mathcal P|p^-(r) I
 \ \preceq\ P_{\rm bad}\
 \preceq\ P^+ +(1-p^+(r))I
\]
as multiplication operators. Propagate exactly through the same padded source:
\[
 D^- -|\mathcal P|p^-(r)B
 \ \preceq\ D_{\rm bad}\
 \preceq\ D^+ +(1-p^+(r))B .
\]
The commuting scalar products here are polynomials in spatial SU(2) links, so they can be inserted in a common finite transfer/Haar moment calculation. Errors are relative to the propagated \(B\), not to absolute signed measure. For rational \(r,\Delta\) the buffers are exact rational binomial values; their rapid decay at fixed gap can also be bounded by a binomial tail estimate, with ceiling accounted for. All inequalities are pointwise on the actual slice, and no approximation to probability mass in the boundary band is needed for a one-sided certificate. Certified weighted polynomial traces and vacuum ratios must still be supplied.

The companion exact integer replay checks noncommuting centered trace/HS identities and positivity, and both rational envelope directions in two-plaquette fixtures (21,224 checks). This is an implementable native measurement prescription, not a measured \(D\), physical Ward sign, or score credit.
