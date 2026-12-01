#!/usr/bin/env python3
# Reviewer script (lens: topology) for 14_coupled_shooting.md, Theorem S.
# Run:  python3 -I -B S_topology_pl_attempt.py      (numpy only, fixed seeds)
# Output: S_topology_pl_attempt.json next to this file.
#
# Attempted refutation of Theorem S for n = 2, N = 2 with piecewise linear maps.
#   W_2 = [0,1]^2, c_2 = id, W_1 = [-1,1]^2, W_0 = prod [a0_i, b0_i] (also degenerate), p in W_0.
#   c_1 : W_2 -> R^2 PL on the fine triangulation, c_1^i < -1 on {x^i = 0}, c_1^i > 1 on {x^i = 1}.
#   X_1 = {x : c_1(x) in W_1}.
#   c_0 : PL on the same triangulation (only its restriction to X_1 is data of the theorem), with
#       c_1^i(x) = -1, x in X_1  =>  c_0^i(x) < a0_i ;   c_1^i(x) = +1, x in X_1  =>  c_0^i(x) > b0_i ,
#   enforced exactly: every triangle meeting the gate set has all three vertex values on the forced side.
# A counterexample would be an instance with no zero of c_0 - p in X_1.
# Quantity computed exactly (combinatorially): the zeros of the PL map c_0 - p in X_1 and the signs of
# their Jacobians.  Assertion tested: signed count == +1 in every instance (hence unsigned count >= 1).
# Negative controls: with one gate type dropped the same code finds instances with no zero in X_1.
import json
import os

import numpy as np

OUT = {}
TOL = 1e-9


# ------------------------------------------------------------------ Lemma 1.1: phi, psi
rng = np.random.default_rng(1125)
cnt = 0
for n in range(1, 7):
    for _ in range(2000):
        x = rng.uniform(-1.0, 1.0, size=n)
        if rng.random() < 0.2:
            x[rng.integers(n)] = rng.choice([-1.0, 1.0])       # boundary of the cube
        ninf, n2 = np.max(np.abs(x)), np.sqrt(np.sum(x * x))
        y = (ninf / n2) * x
        assert abs(np.sqrt(np.sum(y * y)) - ninf) < 1e-12 and np.sqrt(np.sum(y * y)) <= 1 + 1e-12
        back = (np.sqrt(np.sum(y * y)) / np.max(np.abs(y))) * y
        assert np.max(np.abs(back - x)) < 1e-12
        cnt += 1
OUT["L11_phi_psi_cases"] = cnt


# ------------------------------------------------------------------ n = 1, N = 2 (IVT case)
def run_1d(seed, ninst):
    r = np.random.default_rng(seed)
    hist = {}
    for _ in range(ninst):
        g, ref = int(r.integers(4, 9)), 40
        G = g * ref
        U = 3.0 * (2.0 * np.arange(g + 1) / g - 1.0) + r.uniform(-4.0, 4.0, size=g + 1)
        U[0], U[-1] = -r.uniform(1.3, 3.5), r.uniform(1.3, 3.5)
        xs = np.arange(G + 1) / G
        c1 = np.interp(xs, np.arange(g + 1) / g, U)
        a0, b0 = (0.0, 0.0) if r.random() < 0.5 else (-0.4, 0.4)
        p = a0 + (b0 - a0) * r.choice([0.0, 0.5, 1.0, r.random()])
        lo, hi = c1[:-1], c1[1:]
        low = (np.minimum(lo, hi) <= -1.0) & (-1.0 <= np.maximum(lo, hi))    # interval meets {c_1 = -1}
        high = (np.minimum(lo, hi) <= 1.0) & (1.0 <= np.maximum(lo, hi))     # interval meets {c_1 = +1}
        Vm = np.zeros(G + 1, bool)
        Vp = np.zeros(G + 1, bool)
        Vm[:-1] |= low
        Vm[1:] |= low
        Vp[:-1] |= high
        Vp[1:] |= high
        assert not np.any(Vm & Vp)
        c0 = r.uniform(-2.0, 2.0, size=G + 1)
        c0[Vm] = np.minimum(c0[Vm], a0 - r.uniform(0.05, 1.0, size=int(Vm.sum())))
        c0[Vp] = np.maximum(c0[Vp], b0 + r.uniform(0.05, 1.0, size=int(Vp.sum())))
        w = c0 - p
        assert not np.any(w == 0.0)
        ch = w[:-1] * w[1:] < 0
        t = np.where(ch, w[:-1] / np.where(ch, w[:-1] - w[1:], 1.0), 0.0)
        c1z = lo + t * (hi - lo)
        inX = ch & (np.abs(c1z) <= 1.0)
        assert not np.any(inX & (low | high))
        signed = int(np.sum(np.sign(w[1:] - w[:-1])[inX]))
        assert signed == 1, signed
        k = int(inX.sum())
        hist[k] = hist.get(k, 0) + 1
    return {str(k): v for k, v in sorted(hist.items())}


OUT["n1_N2_unsigned_zero_count_histogram"] = run_1d(20261125, 400)


# ------------------------------------------------------------------ n = 2 mesh
def tri_mesh(G):
    n1 = G + 1
    ix, iy = np.meshgrid(np.arange(n1), np.arange(n1), indexing="ij")
    IJ = np.stack([ix.ravel(), iy.ravel()], axis=1)                   # vertex index = ix*n1 + iy
    cx, cy = np.meshgrid(np.arange(G), np.arange(G), indexing="ij")
    v00, v10 = (cx * n1 + cy).ravel(), ((cx + 1) * n1 + cy).ravel()
    v11, v01 = ((cx + 1) * n1 + cy + 1).ravel(), (cx * n1 + cy + 1).ravel()
    tri = np.concatenate([np.stack([v00, v10, v11], 1), np.stack([v00, v11, v01], 1)], 0)   # both CCW
    return IJ, tri


def coarse_pl(U, g, ref, IJ):
    """PL interpolation (cells split by the diagonal (0,0)-(1,1)) of coarse vertex values U[(g+1),(g+1),m]."""
    I = np.minimum(IJ[:, 0] // ref, g - 1)
    J = np.minimum(IJ[:, 1] // ref, g - 1)
    s = ((IJ[:, 0] - I * ref) / ref)[:, None]
    t = ((IJ[:, 1] - J * ref) / ref)[:, None]
    U00, U10, U11, U01 = U[I, J], U[I + 1, J], U[I + 1, J + 1], U[I, J + 1]
    return np.where(s >= t, U00 + s * (U10 - U00) + t * (U11 - U10), U00 + t * (U01 - U00) + s * (U11 - U01))


def gate_flags(c1t, i, val):
    """Triangles meeting {x : c_1^i(x) = val, |c_1^(1-i)(x)| <= 1} (superset up to TOL)."""
    g = c1t[:, :, i] - val
    h = c1t[:, :, 1 - i]
    T = g.shape[0]
    hmin, hmax = np.full(T, np.inf), np.full(T, -np.inf)
    for j, jp in ((0, 1), (1, 2), (2, 0)):
        gj, gp = g[:, j], g[:, jp]
        both = (gj == 0) & (gp == 0)
        cross = (gj * gp <= 0) & ~both
        t = np.where(cross, gj / np.where(cross, gj - gp, 1.0), 0.0)
        he = h[:, j] + t * (h[:, jp] - h[:, j])
        hmin = np.where(cross, np.minimum(hmin, he), hmin)
        hmax = np.where(cross, np.maximum(hmax, he), hmax)
        e0, e1 = np.minimum(h[:, j], h[:, jp]), np.maximum(h[:, j], h[:, jp])
        hmin = np.where(both, np.minimum(hmin, e0), hmin)
        hmax = np.where(both, np.maximum(hmax, e1), hmax)
    return (hmax >= -1.0 - TOL) & (hmin <= 1.0 + TOL)


def zeros_in_X1(c0, c1, p, tri):
    """Zeros of the PL map c_0 - p; returns (triangle index, barycentric, Jacobian sign, in X_1)."""
    w = c0[tri] - p
    det = lambda a, b: a[:, 0] * b[:, 1] - a[:, 1] * b[:, 0]
    d01, d12, d20 = det(w[:, 0], w[:, 1]), det(w[:, 1], w[:, 2]), det(w[:, 2], w[:, 0])
    D = d01 + d12 + d20
    pos = (d01 > 0) & (d12 > 0) & (d20 > 0)
    neg = (d01 < 0) & (d12 < 0) & (d20 < 0)
    # genericity: no zero on an edge or vertex of the triangulation, no degenerate triangle containing 0
    cpos = (d01 >= 0) & (d12 >= 0) & (d20 >= 0) & (D > 0)
    cneg = (d01 <= 0) & (d12 <= 0) & (d20 <= 0) & (D < 0)
    assert np.array_equal(cpos, pos) and np.array_equal(cneg, neg)
    flat = (d01 == 0) & (d12 == 0) & (d20 == 0)
    if np.any(flat):
        wf = w[flat]
        dots = np.stack([np.sum(wf[:, 0] * wf[:, 1], 1), np.sum(wf[:, 1] * wf[:, 2], 1), np.sum(wf[:, 2] * wf[:, 0], 1)], 1)
        assert np.all(dots > 0)                                   # 0 not in the (degenerate) hull
    idx = np.nonzero(pos | neg)[0]
    lam = np.stack([d12, d20, d01], 1)[idx] / D[idx, None]
    sign = np.where(pos[idx], 1, -1)
    c1z = np.einsum("tj,tjk->tk", lam, c1[tri[idx]])
    inX = np.all(np.abs(c1z) <= 1.0, axis=1)
    return idx, lam, sign, inX


def make_c1(r, g, amp):
    base = 3.0 * (2.0 * np.arange(g + 1) / g - 1.0)
    U = np.stack(np.meshgrid(base, base, indexing="ij"), axis=2) + r.uniform(-amp, amp, size=(g + 1, g + 1, 2))
    U[0, :, 0] = -r.uniform(1.3, 3.5, size=g + 1)
    U[-1, :, 0] = r.uniform(1.3, 3.5, size=g + 1)
    U[:, 0, 1] = -r.uniform(1.3, 3.5, size=g + 1)
    U[:, -1, 1] = r.uniform(1.3, 3.5, size=g + 1)
    return U


class Instance:
    def __init__(self, c1, IJ, tri, G):
        self.c1, self.IJ, self.tri, self.G = c1, IJ, tri, G
        n1 = G + 1
        bx0, bx1 = IJ[:, 0] == 0, IJ[:, 0] == G
        by0, by1 = IJ[:, 1] == 0, IJ[:, 1] == G
        # gate of level k = 1 (faces of W_2): strict, and PL on boundary edges => holds on the whole face
        assert np.all(c1[bx0, 0] < -1) and np.all(c1[bx1, 0] > 1) and np.all(c1[by0, 1] < -1) and np.all(c1[by1, 1] > 1)
        c1t = c1[tri]
        self.flag = {}
        self.V = {}
        for i in (0, 1):
            for sgn, val in ((-1, -1.0), (1, 1.0)):
                f = gate_flags(c1t, i, val)
                v = np.zeros(n1 * n1, bool)
                v[tri[f].ravel()] = True
                self.flag[(i, sgn)], self.V[(i, sgn)] = f, v
        self.ok = not (np.any(self.V[(0, -1)] & self.V[(0, 1)]) or np.any(self.V[(1, -1)] & self.V[(1, 1)]))
        self.anyflag = self.flag[(0, -1)] | self.flag[(0, 1)] | self.flag[(1, -1)] | self.flag[(1, 1)]
        vin = np.all(np.abs(c1) <= 1.0, axis=1)
        self.tri_in = np.all(vin[tri], axis=1) & ~self.anyflag        # triangles inside int X_1
        self.tri_vin = vin[tri]

    def force(self, d, a0, b0, r, drop=()):
        """c_0 := d, overwritten on the vertices of gate triangles so that the gates (2.1), k = 0, hold."""
        c0 = d.copy()
        for i in (0, 1):
            if (i, -1) not in drop:
                v = self.V[(i, -1)]
                c0[v, i] = np.minimum(d[v, i], a0[i] - r.uniform(0.05, 1.0, size=int(v.sum())))
            if (i, 1) not in drop:
                v = self.V[(i, 1)]
                c0[v, i] = np.maximum(d[v, i], b0[i] + r.uniform(0.05, 1.0, size=int(v.sum())))
        return c0

    def gates_hold(self, c0, a0, b0, drop=()):
        for i in (0, 1):
            if (i, -1) not in drop and not np.all(c0[self.tri[self.flag[(i, -1)]], i] < a0[i]):
                return False
            if (i, 1) not in drop and not np.all(c0[self.tri[self.flag[(i, 1)]], i] > b0[i]):
                return False
        return True

    def count(self, c0, p):
        idx, lam, sign, inX = zeros_in_X1(c0, self.c1, p, self.tri)
        # a triangle carrying a zero and not meeting the gate sets lies inside X_1 or outside X_1
        nf = ~self.anyflag[idx]
        assert np.all(self.tri_in[idx][nf] == inX[nf])
        return int(np.sum(sign[inX])), int(np.sum(inX)), idx[inX], lam[inX], sign[inX]


def targets(r, degenerate):
    if degenerate:
        a0 = b0 = np.zeros(2)
        return a0, b0, [np.zeros(2)]
    a0, b0 = np.array([-0.5, -0.3]), np.array([0.4, 0.6])
    ps = [a0.copy(), b0.copy(), np.array([a0[0], b0[1]]), 0.5 * (a0 + b0), a0 + (b0 - a0) * r.random(2)]
    return a0, b0, ps


def designs(r, inst, g, ref):
    IJ, c1 = inst.IJ, inst.c1
    nv = IJ.shape[0]
    x = IJ / inst.G
    out = {
        "noise": r.uniform(-2.0, 2.0, size=(nv, 2)),
        "smooth": coarse_pl(r.uniform(-2.0, 2.0, size=(g + 1, g + 1, 2)), g, ref, IJ),
        "affine_in_x": 6.0 * (x - 0.5),
        "minus_c1": -2.0 * c1,
        "swap_c1": 2.0 * c1[:, ::-1],
        "rot_c1": 2.0 * np.stack([-c1[:, 1], c1[:, 0]], axis=1),
    }
    for k in ("affine_in_x", "minus_c1", "swap_c1", "rot_c1"):       # generic position w.r.t. the mesh
        out[k] = out[k] + 1e-3 * r.random((nv, 2))
    for s1 in (-2.0, 2.0):
        for s2 in (-2.0, 2.0):
            out["greedy_%+d_%+d" % (s1, s2)] = np.tile(np.array([s1, s2]), (nv, 1)) + 0.01 * r.random((nv, 2))
    return out


# ------------------------------------------------------------------ n = 2, N = 2: random instances
r = np.random.default_rng(20261125)
g, ref = 6, 20
G = g * ref
IJ, tri = tri_mesh(G)
orient = (IJ[tri[:, 1], 0] - IJ[tri[:, 0], 0]) * (IJ[tri[:, 2], 1] - IJ[tri[:, 0], 1]) - \
         (IJ[tri[:, 1], 1] - IJ[tri[:, 0], 1]) * (IJ[tri[:, 2], 0] - IJ[tri[:, 0], 0])
assert np.all(orient > 0)

hist, skipped, ninst, ncases = {}, 0, 0, 0
c1_preimage_hist = {}
hill = []
while ninst < 40:
    amp = float(r.choice([0.0, 1.5, 3.0, 4.0]))
    c1 = coarse_pl(make_c1(r, g, amp), g, ref, IJ)
    inst = Instance(c1, IJ, tri, G)
    if not inst.ok:
        skipped += 1
        continue
    ninst += 1
    # folding of c_1: preimages of the centre of W_1 (signed count must be +1 by Lemma 1.2 / degree)
    sgn1, cnt1, _, _, _ = Instance.count(type("Z", (), {"c1": np.zeros_like(c1), "tri": tri, "anyflag": np.zeros(len(tri), bool),
                                                    "tri_in": np.ones(len(tri), bool)})(), c1, np.array([0.137, -0.211]))
    assert sgn1 == 1
    c1_preimage_hist[cnt1] = c1_preimage_hist.get(cnt1, 0) + 1
    for degenerate in (True, False):
        a0, b0, ps = targets(r, degenerate)
        for name, d in designs(r, inst, g, ref).items():
            c0 = inst.force(d, a0, b0, r)
            assert inst.gates_hold(c0, a0, b0)
            for p in ps:
                signed, unsigned, zi, _, _ = inst.count(c0, p)
                assert signed == 1, (name, signed, unsigned)
                assert unsigned >= 1
                key = name.split("_")[0]
                hist.setdefault(key, {})
                hist[key][unsigned] = hist[key].get(unsigned, 0) + 1
                ncases += 1
    # adversarial local search on c_0 (degenerate W_0, p = 0): try to delete zeros one at a time
    if ninst <= 8:
        a0 = b0 = np.zeros(2)
        p = np.zeros(2)
        d = coarse_pl(r.uniform(-2.0, 2.0, size=(g + 1, g + 1, 2)), g, ref, IJ)
        c0 = inst.force(d, a0, b0, r)
        signed, unsigned, zi, _, _ = inst.count(c0, p)
        best, start = unsigned, unsigned
        forced = {i: (inst.V[(i, -1)] | inst.V[(i, 1)]) for i in (0, 1)}
        for it in range(400):
            t = int(zi[r.integers(len(zi))])
            trial = c0.copy()
            for v in tri[t]:
                for i in (0, 1):
                    if not forced[i][v]:
                        trial[v, i] = r.uniform(-2.0, 2.0)
            assert inst.gates_hold(trial, a0, b0)
            s2, u2, z2, _, _ = inst.count(trial, p)
            assert s2 == 1 and u2 >= 1
            if u2 <= unsigned:
                c0, unsigned, zi = trial, u2, z2
            best = min(best, u2)
        hill.append({"start": start, "best": best})

OUT["n2_N2_random"] = {
    "instances": ninst, "instances_skipped_mesh_too_coarse": skipped, "cases": ncases,
    "signed_count_always": 1,
    "unsigned_zero_count_histogram_by_design": {k: {str(m): c for m, c in sorted(v.items())} for k, v in sorted(hist.items())},
    "number_of_preimages_of_an_interior_point_under_c1_histogram": {str(k): v for k, v in sorted(c1_preimage_hist.items())},
    "local_search_unsigned_counts": hill,
}

# ------------------------------------------------------------------ n = 2, N = 2: hand-built attempt (hole over the zero)
x = IJ / G
bump = np.maximum(0.0, 1.0 - np.max(np.abs(x - 0.5), axis=1) / 0.12)
c1 = 3.0 * (2.0 * x - 1.0)
c1[:, 0] += 4.0 * bump                                    # c_1^1 > 1 on an island around (1/2,1/2): hole of X_1
inst = Instance(c1, IJ, tri, G)
assert inst.ok
centre_c1 = c1[(G // 2) * (G + 1) + G // 2]
assert centre_c1[0] > 1.0                                  # centre not in X_1
a0 = b0 = np.zeros(2)
p = np.zeros(2)
d = 6.0 * (x - 0.5) + np.array([0.0123, -0.0077])          # its only zero is near the centre (in the hole)
rr = np.random.default_rng(7)
# (a) all gates enforced
c0 = inst.force(d, a0, b0, rr)
assert inst.gates_hold(c0, a0, b0)
signed, unsigned, zi, lam, sg = inst.count(c0, p)
assert signed == 1 and unsigned >= 1
zpos = np.einsum("tj,tjk->tk", lam, x[tri[zi]])
# (b) negative control: gate c_1^1 = +1 dropped on the boundary of the hole only
hole_vertices = inst.V[(0, 1)] & (np.max(np.abs(x - 0.5), axis=1) < 0.14)
assert hole_vertices.any()
c0b = c0.copy()
c0b[hole_vertices, 0] = d[hole_vertices, 0]
left = hole_vertices & (x[:, 0] < 0.5)
assert np.any(c0b[left, 0] < 0)                           # gate violated there
sb, ub, _, _, _ = inst.count(c0b, p)
assert ub == 0 and sb == 0
OUT["n2_N2_hole_attempt"] = {
    "c1_at_centre": centre_c1.tolist(),
    "all_gates": {"signed": signed, "unsigned": unsigned, "zeros_x": zpos.round(6).tolist(), "jacobian_signs": sg.tolist()},
    "gate_dropped_on_hole_boundary": {"signed": sb, "unsigned": ub},
}

# ------------------------------------------------------------------ negative controls on random instances
r = np.random.default_rng(99)
nc = {"drop_(c1^1=+1)": 0, "drop_(c1^2=-1)": 0}
tot = 0
while tot < 10:
    c1 = coarse_pl(make_c1(r, g, 3.0), g, ref, IJ)
    inst = Instance(c1, IJ, tri, G)
    if not inst.ok:
        continue
    tot += 1
    a0 = b0 = np.zeros(2)
    nv = IJ.shape[0]
    d = np.tile(np.array([-2.0, 2.0]), (nv, 1)) + 0.01 * r.random((nv, 2))
    c0 = inst.force(d, a0, b0, r, drop=((0, 1),))
    assert inst.gates_hold(c0, a0, b0, drop=((0, 1),))
    if inst.count(c0, np.zeros(2))[1] == 0:
        nc["drop_(c1^1=+1)"] += 1
    c0 = inst.force(d, a0, b0, r, drop=((1, -1),))
    if inst.count(c0, np.zeros(2))[1] == 0:
        nc["drop_(c1^2=-1)"] += 1
assert nc["drop_(c1^1=+1)"] == tot and nc["drop_(c1^2=-1)"] == tot
OUT["negative_controls_instances_without_zero"] = {"instances": tot, **nc}

# ------------------------------------------------------------------ n = 2, N = 3: three meshes
# W_3 = [0,1]^2, c_3 = id; c_2 PL on the coarse mesh (window W_2 = [-1,1]^2); c_1 PL on the medium mesh
# (window W_1 = [-1,1]^2), gates k = 1 enforced on medium triangles meeting {c_2^i = -+1} n X_2;
# c_0 PL on the fine mesh, gates k = 0 enforced on fine triangles meeting {c_1^i = -+1} n X_1,
# X_1 = {c_2 in W_2} n {c_1 in W_1}.  Assertion: signed count of zeros of c_0 - p in X_1 is +1.
def gate_flags_multi(gam, others):
    """Triangles on which {gam = 0} meets, for each h in others separately, {|h| <= 1} (superset of the gate set)."""
    T = gam.shape[0]
    ok = np.ones(T, bool)
    anyc = np.zeros(T, bool)
    for h in others:
        hmin, hmax = np.full(T, np.inf), np.full(T, -np.inf)
        for j, jp in ((0, 1), (1, 2), (2, 0)):
            gj, gp = gam[:, j], gam[:, jp]
            both = (gj == 0) & (gp == 0)
            cross = (gj * gp <= 0) & ~both
            anyc |= cross | both
            t = np.where(cross, gj / np.where(cross, gj - gp, 1.0), 0.0)
            he = h[:, j] + t * (h[:, jp] - h[:, j])
            hmin = np.where(cross, np.minimum(hmin, he), hmin)
            hmax = np.where(cross, np.maximum(hmax, he), hmax)
            e0, e1 = np.minimum(h[:, j], h[:, jp]), np.maximum(h[:, j], h[:, jp])
            hmin = np.where(both, np.minimum(hmin, e0), hmin)
            hmax = np.where(both, np.maximum(hmax, e1), hmax)
        ok &= (hmax >= -1.0 - TOL) & (hmin <= 1.0 + TOL)
    return ok & anyc


def forced_sets(tri_, nv, level_fn, others_of):
    V, F = {}, {}
    for i in (0, 1):
        for sgn in (-1, 1):
            f = gate_flags_multi(level_fn[:, i][tri_] - float(sgn), [o[tri_] for o in others_of(i)])
            v = np.zeros(nv, bool)
            v[tri_[f].ravel()] = True
            V[(i, sgn)], F[(i, sgn)] = v, f
    return V, F


r = np.random.default_rng(31125)
gc, r1, r2 = 4, 8, 12
gm, gf = gc * r1, gc * r1 * r2
IJm, trim = tri_mesh(gm)
IJf, trif = tri_mesh(gf)
n3_hist, n3_cases, n3_inst, n3_skip = {}, 0, 0, 0
while n3_inst < 6:
    amp = float(r.choice([1.5, 3.0]))
    Uc = make_c1(r, gc, amp)
    c2m = coarse_pl(Uc, gc, r1, IJm)                              # c_2 at medium vertices
    # level-1 gates on the medium mesh
    Vm_, Fm_ = forced_sets(trim, IJm.shape[0], c2m, lambda i: [c2m[:, 1 - i]])
    if np.any(Vm_[(0, -1)] & Vm_[(0, 1)]) or np.any(Vm_[(1, -1)] & Vm_[(1, 1)]):
        n3_skip += 1
        continue
    kind = int(r.integers(3))
    if kind == 0:
        d1 = coarse_pl(r.uniform(-2.5, 2.5, size=(gc + 1, gc + 1, 2)), gc, r1, IJm)
    elif kind == 1:
        d1 = 1.7 * c2m[:, ::-1] + coarse_pl(r.uniform(-0.8, 0.8, size=(gc + 1, gc + 1, 2)), gc, r1, IJm)
    else:
        d1 = -1.5 * c2m + coarse_pl(r.uniform(-1.0, 1.0, size=(gc + 1, gc + 1, 2)), gc, r1, IJm)
    c1m = d1.copy()
    for i in (0, 1):
        v = Vm_[(i, -1)]
        c1m[v, i] = np.minimum(d1[v, i], -1.0 - r.uniform(0.05, 0.3, size=int(v.sum())))
        v = Vm_[(i, 1)]
        c1m[v, i] = np.maximum(d1[v, i], 1.0 + r.uniform(0.05, 0.3, size=int(v.sum())))
    for i in (0, 1):                                                # gates k = 1 hold on the gate triangles
        assert np.all(c1m[trim[Fm_[(i, -1)]], i] < -1.0) and np.all(c1m[trim[Fm_[(i, 1)]], i] > 1.0)
    # fine mesh
    c2f = coarse_pl(Uc, gc, r1 * r2, IJf)
    c1f = coarse_pl(c1m.reshape(gm + 1, gm + 1, 2), gm, r2, IJf)
    bx0, bx1, by0, by1 = IJf[:, 0] == 0, IJf[:, 0] == gf, IJf[:, 1] == 0, IJf[:, 1] == gf
    assert np.all(c2f[bx0, 0] < -1) and np.all(c2f[bx1, 0] > 1) and np.all(c2f[by0, 1] < -1) and np.all(c2f[by1, 1] > 1)
    Vf_, Ff_ = forced_sets(trif, IJf.shape[0], c1f, lambda i: [c1f[:, 1 - i], c2f[:, 0], c2f[:, 1]])
    if np.any(Vf_[(0, -1)] & Vf_[(0, 1)]) or np.any(Vf_[(1, -1)] & Vf_[(1, 1)]):
        n3_skip += 1
        continue
    n3_inst += 1
    anyf = Ff_[(0, -1)] | Ff_[(0, 1)] | Ff_[(1, -1)] | Ff_[(1, 1)]
    nvf = IJf.shape[0]
    xf = IJf / gf
    dz = {
        "smooth": coarse_pl(r.uniform(-2.0, 2.0, size=(gc + 1, gc + 1, 2)), gc, r1 * r2, IJf),
        "affine_in_x": 6.0 * (xf - 0.5) + 1e-3 * r.random((nvf, 2)),
        "minus_c1": -2.0 * c1f + 1e-3 * r.random((nvf, 2)),
        "greedy_pp": np.tile(np.array([2.0, 2.0]), (nvf, 1)) + 0.01 * r.random((nvf, 2)),
        "greedy_mp": np.tile(np.array([-2.0, 2.0]), (nvf, 1)) + 0.01 * r.random((nvf, 2)),
    }
    for degenerate in (True, False):
        a0, b0, ps = targets(r, degenerate)
        for name, d in dz.items():
            c0 = d.copy()
            for i in (0, 1):
                v = Vf_[(i, -1)]
                c0[v, i] = np.minimum(d[v, i], a0[i] - r.uniform(0.05, 1.0, size=int(v.sum())))
                v = Vf_[(i, 1)]
                c0[v, i] = np.maximum(d[v, i], b0[i] + r.uniform(0.05, 1.0, size=int(v.sum())))
            for i in (0, 1):
                assert np.all(c0[trif[Ff_[(i, -1)]], i] < a0[i]) and np.all(c0[trif[Ff_[(i, 1)]], i] > b0[i])
            for p in ps:
                idx, lam, sign, in1 = zeros_in_X1(c0, c1f, p, trif)
                c2z = np.einsum("tj,tjk->tk", lam, c2f[trif[idx]])
                inX = in1 & np.all(np.abs(c2z) <= 1.0, axis=1)
                assert not np.any(anyf[idx])                         # no zero in a gate triangle
                signed, unsigned = int(np.sum(sign[inX])), int(np.sum(inX))
                assert signed == 1, (name, signed, unsigned)
                n3_hist.setdefault(name, {})
                n3_hist[name][unsigned] = n3_hist[name].get(unsigned, 0) + 1
                n3_cases += 1
OUT["n2_N3_random"] = {"instances": n3_inst, "instances_skipped_mesh_too_coarse": n3_skip, "cases": n3_cases,
                       "signed_count_always": 1,
                       "unsigned_zero_count_histogram_by_design": {k: {str(m): c for m, c in sorted(v.items())} for k, v in sorted(n3_hist.items())}}

OUT["status"] = "all assertions passed"
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "S_topology_pl_attempt.json"), "w") as fh:
    json.dump(OUT, fh, indent=1, sort_keys=True)
print(json.dumps(OUT, sort_keys=True))
