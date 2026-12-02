# Separating a small odd transition gap from a low odd energy

Use the original native positive transfer \(T\) on a fixed spatial lattice at fixed bare parameters, time-step normalization and Gauss projection. Only the AP temporal circumference and displacement vary. Take the same normalized canonical marks at both circumferences. Let \(\Lambda=\|T\|\), \(\varepsilon_i=-\log(\lambda_i/\Lambda)\ge0\), and \(\widetilde Z(n)=\operatorname{Tr}(T/\Lambda)^n\). Assume the positive transfer has trace-class powers at both circumferences. Zero eigenvalues can be omitted at the separated clocks.

For \(0<\ell<d\le n/2\), use the shorter circumference \(n'=n-2\ell\) and displacement \(d'=d-\ell\). The projected spectral Gram before division by \(\widetilde Z\) receives the paired scalar factor
\[
2e^{-n(\varepsilon_e+\varepsilon_o)/2}
 \cosh\big((n/2-d)(\varepsilon_e-\varepsilon_o)\big).
\]
Going from \((n',d')\) to \((n,d)\) leaves the cosh factor unchanged and multiplies the weight by \(e^{-\ell(\varepsilon_e+\varepsilon_o)}\). Thus after any common momentum or gap restriction, the part with mean pair energy greater than \(u\) is bounded in Loewner order by
\[
e^{-2\ell u}\frac{\widetilde Z(n')}{\widetilde Z(n)}H_{n',d'}.
\]
This complements the [three-clock band](ODD_THREE_PHYSICAL_CLOCKS.md): a small transition gap alone can come from pairs for which both energies are high.

In one probe direction suppose the \(n=N\) band \(|\varepsilon_e-\varepsilon_o|\le K/N\) has mass at least \(\sigma>0\), and the shorter Gram is at most \(M\). Write \(\Delta_o=\inf_{o}\varepsilon_o\). Every pair in the band has mean at least \(\max(0,\Delta_o-K/(2N))\), so
\[
 \Delta_o\le \frac K{2N}+
 \frac{\log(\widetilde Z(n')/\widetilde Z(N))+\log(M/\sigma)}{2\ell}.
\]
The bound states an odd energy above the global ground; identifying that ground as even is a separate parity question. If \(\ell/N\) is bounded away from zero, and the partition ratio and renormalized shorter reading are bounded, one gets a genuine odd energy \(O(1/N)\). On a space with a uniform band Gram margin the same comparison isolates a positive sub-band of bounded mean energy in every direction.

The missing ratio is the integral of the vacuum-subtracted thermal energy between the two aspects: \(\log(\widetilde Z(n')/\widetilde Z(N))=\int_{n'}^N\langle\varepsilon\rangle_s\,ds\) whenever the derivative is defined, or by a one-sided endpoint limit. Hence a surviving band and \(N\Delta_o\to\infty\), with bounded shorter Gram, would require a diverging *physical* thermal mean energy somewhere in this aspect interval. No such bound for the actual tuned history is supplied by this identity or by a volume-extensive bare pressure estimate.

Checked the paired clock identity exactly in 256,896 integer cases. Use only aspect changes compatible with the same native transfer; this is not a comparison across independently tuned bare masses.
