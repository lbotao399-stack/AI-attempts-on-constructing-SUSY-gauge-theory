# Heavy free AP large-clock blocks for fixed active support

This supplies an analytic common large-\(N\) input for the perpendicular \(N=36\) and centered \(N=48\) conditional calculations. It applies to the *free* Wilson inverse at \(m=-1/2\), not the interacting exterior. The physical clock \(t=N/3\), bounded integer clock offset \(s\), and bounded spatial displacement \(z\) are held in the original AP geometry. Put \(P_\pm=(1\pm\gamma_0)/2\). In the convention of the directed AP replays,
\[
 G_N(t+s,z)
 =-2P_-\otimes I_3\,2^{-(t+s)}\left(\frac{3}{4\pi t}\right)^{3/2}
   +O\!\left(2^{-t}t^{-5/2}\right).
\]
At negative time replace \(P_-\) by \(P_+\) and use the absolute clock in the factor \(2^{-|t+s|}\). The error is uniform for a fixed finite set of offsets. The antiperiodic seam and both images are retained before expansion.

## Unique low-momentum contribution

With spatial momentum \(p\), set \(x_i=1-\cos p_i\), \(u=\sum_i x_i\), \(B=.5+u\), and \(S=\sum_i\sin^2 p_i\). The exact temporal decay is \(\rho=e^{-E}\), \(\cosh E=(1+B^2+S)/(2B)\). The identity
\[
 (1+B^2+S)-\tfrac52 B=\tfrac12 u+2\sum_{i<j}x_ix_j
\]
gives a unique minimum \(E(0)=\log 2\), and \(E-\log 2\ge c|p|^2\) on the Brillouin cube. For small \(p\), \(B=.5+|p|^2/2+O(|p|^4)\), \(S=|p|^2+O(|p|^4)\), so
\[
 E(p)=\log 2+\tfrac13|p|^2+O(|p|^4).
\]
Writing \(D=\sqrt{((B-1)^2+S)((B+1)^2+S)}\), the exact time sum uses \(g_d=(\rho^{|d|}-\rho^{N-|d|})/[D(1+\rho^N)]\). The second image and AP denominator changes contribute only \(O(2^{-t}e^{-cN})\) at the stated clocks. For the forward first image the scalar and temporal Fourier coefficients relative to \(\rho^{t+s}\) are \((B-(\rho+\rho^{-1})/2)/D\) and \((\rho^{-1}-\rho)/(2D)\), with values \(-1,+1\) at zero. Spatial coefficients after \(p\leftrightarrow -p\) pairing are proportional to \(\sin p_j\sin(p\cdot z)/D\), hence \(O(|p|^2)\). The scalar/time displacement phase likewise contributes \(1+O(|p|^2)\). This gives the leading \(-2P_-\) rather than a scalar temporal exponential.

For completeness, the mesh-to-Gaussian estimate uses \(k=\sqrt t\,p\), mesh spacing \(2\pi\sqrt t/N\). The Taylor remainder in \(t(E-\log2)\) is \(O(|k|^4/t)\) on a fixed small \(p\)-ball; the inequality for the difference of the two decaying exponentials bounds its sum by \(C t^{-1}(1+|k|^4)e^{-c|k|^2}\) in scaled Gaussian units. Away from the ball the sum is exponentially small. Gaussian midpoint cubature on the rescaled mesh has error \(O(t/N^2)=O(t^{-1})\): integrating a Taylor expansion around each cell center cancels the linear term, and the sum of cell volumes times the cell-suprema of the Gaussian second derivatives is bounded uniformly for fine mesh. Truncating the Gaussian beyond the rescaled Brillouin cube has exponentially small cost. The Gaussian leading integral with the original \((2\pi)^{-3}\) measure is \((3/(4\pi t))^{3/2}\).

## Consequence for conditional cubic replays

For two clusters with a fixed number of update and pin sites, paired across the physical clock, every leading cross block factors into a source clock weight, a sink clock weight, and the same rank-two spin projector with color identity. In particular the leading cross operator has rank at most six, and the correction is \(O(t^{-1})\) relative to its common scalar scale \(a_t=2^{-t}t^{-3/2}\). The rank reduction is a proven asymptotic statement on the original AP kernel; no small numerical singular value is silently dropped.

On a fixed support where the isolated local dress matrices are uniformly bounded, a contribution homogeneous of crossing order three has an \(O(a_t^3/t)\) replacement error when only these crossing blocks (including pin-to-update and direct pin-to-pin blocks) are replaced by the leading projector. The closed sea trace of degree two times the one-bridge mark is included. Higher crossed terms of degree at least five are \(O(a_t^5)\) by the same resolvent/Pfaffian majorants. These are absolute statements for bounded pin maps and fixed geometry, before the native volume factor. Whether the leading integrated tensor vanishes or has the required sign still requires the isolated gauge and source contractions at the running \(\beta\). Neither a general fixed-exterior sign nor the unrestricted signed Wilson integral follows from the free projector.
