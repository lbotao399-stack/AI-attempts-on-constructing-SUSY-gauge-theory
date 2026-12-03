# Certified native mass windows without mass-coefficient reconstruction

For real mass polynomial \(f\) of degree \(d\) on \([m_0-r,m_0+r]\), \(q(\theta)=f(m_0+r\cos\theta)\) is trigonometric degree \(d\). Bernstein's trig inequality is \(\|q'\|_\infty\le d\|q\|_\infty\). Taking a cosine grid \(j\pi/M\) gives a nearest point within \(\pi/(2M)\) and therefore
\[
 \|f\|_\infty\le \frac{\max_j |f(m_0+r\cos(j\pi/M))|}{1-\pi d/(2M)}.
\]
The grid has linearly many points for a fixed error multiplier. Use rigorous evaluations or intervals around the real algebraic nodes; no high-degree coefficient transform or Taylor-degree padding is required. At the nodes evaluate the actual already-combined native \(E,E'\) and associated Ward row vectors under the common mass proposal, forming \(Q',D'\) by the [existing confluent formula](RG_CONFLUENT_FINITE_DEPTH_ROOT_BERNSTEIN.md). Integrate differentiated contacts in the original row convention. A determinant at the center and a rigorously bounded derivative give its floor over the window.

Alternatively, suppose a certified broader-strip \(|h|\le R\) bound \(\|f\|\le B\) is available. With \(|h|\le R/2\) one can use \(q(\theta)=f(m_0+R\cos\theta)\) and the first two trigonometric Bernstein bounds, solving \(q''=-R\cos\theta f'+R^2\sin^2\theta f''\). This gives \(|f''|\le 3d^2B/R^2\) for \(d\ge1\) and hence \(\sup_{|h|\le r}|f'|\le |f'(m_0)|+3d^2Br/R^2\). For a constant polynomial use zero derivative. This turns an available broader native contrast envelope and center derivative into a checkable window size. The radius must contain the transported anchor uncertainty and maintain the derived determinant and slope margins. Neither method supplies a native margin for an exponentially small signal or a new mass root.
