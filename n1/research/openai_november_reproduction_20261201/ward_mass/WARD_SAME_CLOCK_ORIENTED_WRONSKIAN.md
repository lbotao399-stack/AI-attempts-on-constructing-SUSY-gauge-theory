# Oriented comparison in the complete native Wronskian scale

At the chosen physical clock use \(c_\pm=c_2\pm c_1,\ s_\pm=s_2\pm s_1,\ \tau_\pm=\tau_2\pm\tau_1\). For \(c_\pm>0\), set \(g_\pm=-s_\pm/c_\pm,\ r_\pm=\tau_\pm/c_\pm\). The exact Wronskian and numerator obey
\[
W=c_1s_1-c_2s_2=\tfrac12 c_+c_-(g_++g_-),\qquad
P/W=\frac{g_+r_- -g_-r_+}{g_++g_-},
\]
with \(P=s_2\tau_1-s_1\tau_2\). If \(W>0\) then a sufficient sign certificate is \(r_+-r_->|x||r_++r_-|\), where \(x=(g_+-g_-)/(g_++g_-)\); the exact strict condition is \(r_+-r_->x(r_++r_-)\). This does not require that \(g_\pm\) be positive separately. A signed complement need not inherit positive \(c_\pm\) or \(W\), so check them in the same law before using this ratio.

There is a stronger sufficient comparison when the two slope columns are separately negative on every component of a same-clock decomposition. Put \(p_{i,\pm}=-s_{i,\pm}>0\), \(v_{i,\pm}=\tau_{i,\pm}/p_{i,\pm}\) for the true restriction and complement, or any finite set of sectors with positive mixture coefficients \(w_i\). Expanding the two independent histories gives exactly
\[
2P=\sum_{i,j}w_i w_j p_{i,+}p_{j,-}(v_{j,-}-v_{i,+}).
\]
Thus the single separation \(\max_j v_{j,-}<\min_i v_{i,+}\) orders all mixed and self terms without requiring an absolute small-complement estimate. Without that stronger sign information use the original [oriented complement matrix](../majorana_elimination/ward_cap_oriented_complement_test.md) or the full normalized comparison. No current response or separation for the unrestricted complement is asserted.
