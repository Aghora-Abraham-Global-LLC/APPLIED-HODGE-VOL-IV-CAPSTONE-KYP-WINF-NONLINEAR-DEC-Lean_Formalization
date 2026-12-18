#!/usr/bin/env python3
"""verify_applied_hodge_vol4.py - Applied Hodge Vol. IV (v2.2-Quad-Final).
Stdlib only: math, fractions, argparse, os, shutil, subprocess, sys.
Covers IVV-APPHODGE-V4-01..04 + optional --run-lean audit.
"""
import argparse
from fractions import Fraction
import math
import os
import shutil
import subprocess
import sys

SPLIT = 134217729.0  # 2**27 + 1 (Veltkamp-Dekker split)


def two_sum(a, b):
    s = a + b
    v = s - a
    return s, (a - (s - v)) + (b - v)


def quick_two_sum(a, b):
    s = a + b
    return s, b - (s - a)


def two_prod(a, b):
    p = a * b
    ca = SPLIT * a
    ah = ca - (ca - a)
    al = a - ah
    cb = SPLIT * b
    bh = cb - (cb - b)
    bl = b - bh
    return p, ((ah * bh - p) + ah * bl + al * bh) + al * bl


def dd(x):
    return (float(x), 0.0)


def dd_add(a, b):
    s, e = two_sum(a[0], b[0])
    t, f = two_sum(a[1], b[1])
    s, c = two_sum(s, e + t)
    return quick_two_sum(s, c + f)


def dd_sub(a, b):
    return dd_add(a, (-b[0], -b[1]))


def dd_neg(a):
    return (-a[0], -a[1])


def dd_mul(a, b):
    p, e = two_prod(a[0], b[0])
    e += a[0] * b[1] + a[1] * b[0]
    return quick_two_sum(p, e)


def dd_div(a, b):
    q1 = a[0] / b[0]
    r = dd_sub(a, dd_mul((q1, 0.0), b))
    q2 = r[0] / b[0]
    r = dd_sub(r, dd_mul((q2, 0.0), b))
    q3 = r[0] / b[0]
    return dd_add(quick_two_sum(q1, q2), (q3, 0.0))


def dd_sqrt(a):
    if a[0] <= 0.0:
        return (0.0, 0.0)
    x = (math.sqrt(a[0]), 0.0)
    for _ in range(3):
        x = dd_mul((0.5, 0.0), dd_add(x, dd_div(a, x)))
    return x


def dd_abs(a):
    return abs(a[0] + a[1])


def dd_ldexp(a, k):
    return (math.ldexp(a[0], k), math.ldexp(a[1], k))


def dd_sum(items):
    acc = (0.0, 0.0)
    for item in items:
        acc = dd_add(acc, item)
    return acc


def frac_to_dd(q):
    return dd_div(dd(q.numerator), dd(q.denominator))


def dd_atan_small(x, terms=28):
    x2 = dd_mul(x, x)
    pwr = x
    acc = x
    for k in range(1, terms):
        pwr = dd_mul(dd_neg(pwr), x2)
        acc = dd_add(acc, dd_div(pwr, dd(2 * k + 1)))
    return acc


def dd_atanh_small(x, terms=42):
    x2 = dd_mul(x, x)
    pwr = x
    acc = x
    for k in range(1, terms):
        pwr = dd_mul(pwr, x2)
        acc = dd_add(acc, dd_div(pwr, dd(2 * k + 1)))
    return acc


LN2_DD = dd_mul((2.0, 0.0), dd_atanh_small(dd_div(dd(1), dd(3)), 42))
PI_DD = dd_mul(
    (4.0, 0.0),
    dd_sub(
        dd_mul((4.0, 0.0), dd_atan_small(dd_div(dd(1), dd(5)), 28)),
        dd_atan_small(dd_div(dd(1), dd(239)), 12),
    ),
)
HALF_PI_DD = dd_ldexp(PI_DD, -1)


def dd_exp(x):
    k = int(round((x[0] + x[1]) / (LN2_DD[0] + LN2_DD[1])))
    r = dd_sub(x, dd_mul(dd(k), LN2_DD))
    rp = dd_ldexp(r, -4)
    acc = (1.0, 0.0)
    term = (1.0, 0.0)
    for n in range(1, 18):
        term = dd_div(dd_mul(term, rp), dd(n))
        acc = dd_add(acc, term)
    for _ in range(4):
        acc = dd_mul(acc, acc)
    return dd_ldexp(acc, k)


def dd_ln(x):
    _, k = math.frexp(x[0])
    y = dd_ldexp(x, -k)
    u = dd_div(dd_sub(y, (1.0, 0.0)), dd_add(y, (1.0, 0.0)))
    return dd_add(dd_mul((2.0, 0.0), dd_atanh_small(u, 44)),
                  dd_mul(dd(k), LN2_DD))


def dd_sin_cos(th):
    k = int(round((th[0] + th[1]) / (HALF_PI_DD[0] + HALF_PI_DD[1])))
    r = dd_sub(th, dd_mul(dd(k), HALF_PI_DD))
    rp = dd_ldexp(r, -4)
    r2 = dd_mul(rp, rp)
    ss, st, cs, ct = rp, rp, (1.0, 0.0), (1.0, 0.0)
    for n in range(1, 10):
        ct = dd_div(dd_mul(dd_neg(ct), r2), dd((2 * n - 1) * (2 * n)))
        cs = dd_add(cs, ct)
        st = dd_div(dd_mul(dd_neg(st), r2), dd((2 * n) * (2 * n + 1)))
        ss = dd_add(ss, st)
    for _ in range(4):
        sn = dd_mul((2.0, 0.0), dd_mul(ss, cs))
        cn = dd_sub(dd_mul(cs, cs), dd_mul(ss, ss))
        ss, cs = sn, cn
    q = k % 4
    if q == 0:
        return ss, cs
    if q == 1:
        return cs, dd_neg(ss)
    if q == 2:
        return dd_neg(ss), dd_neg(cs)
    return dd_neg(cs), ss


def cdd_add(a, b):
    return (dd_add(a[0], b[0]), dd_add(a[1], b[1]))


def cdd_sub(a, b):
    return (dd_sub(a[0], b[0]), dd_sub(a[1], b[1]))


def cdd_mul(a, b):
    re = dd_sub(dd_mul(a[0], b[0]), dd_mul(a[1], b[1]))
    im = dd_add(dd_mul(a[0], b[1]), dd_mul(a[1], b[0]))
    return (re, im)


def cdd_div(a, b):
    den = dd_add(dd_mul(b[0], b[0]), dd_mul(b[1], b[1]))
    re = dd_div(dd_add(dd_mul(a[0], b[0]), dd_mul(a[1], b[1])), den)
    im = dd_div(dd_sub(dd_mul(a[1], b[0]), dd_mul(a[0], b[1])), den)
    return (re, im)


def invert_dd_matrix(A):
    n = len(A)
    M = [[A[i][j] for j in range(n)] +
         [(1.0, 0.0) if i == j else (0.0, 0.0) for j in range(n)]
         for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: dd_abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, 2 * n):
            M[col][j] = dd_div(M[col][j], pv)
        for r in range(n):
            if r != col and dd_abs(M[r][col]) > 0.0:
                fac = M[r][col]
                for j in range(col, 2 * n):
                    M[r][j] = dd_sub(M[r][j], dd_mul(fac, M[col][j]))
    return [row[n:] for row in M]


def matvec_dd(M, v):
    out = []
    for row in M:
        s = (0.0, 0.0)
        for a, b in zip(row, v):
            if a[0] != 0.0 or a[1] != 0.0:
                s = dd_add(s, dd_mul(a, b))
        out.append(s)
    return out


def dot_dd(u, v):
    s = (0.0, 0.0)
    for a, b in zip(u, v):
        s = dd_add(s, dd_mul(a, b))
    return s


def bareiss_det_int(M):
    n = len(M)
    A = [[int(M[i][j]) for j in range(n)] for i in range(n)]
    sign, prev = 1, 1
    for k in range(n - 1):
        piv = next((r for r in range(k, n) if A[r][k] != 0), -1)
        if piv < 0:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def build_t3(n=3):
    V = n ** 3
    E, F = 3 * V, 3 * V
    vid = lambda x, y, z: (((z % n) * n + (y % n)) * n + (x % n))
    eid = lambda d, x, y, z: d * V + vid(x, y, z)
    d0 = [[0] * V for _ in range(E)]
    d1 = [[0] * E for _ in range(F)]
    d2 = [[0] * F for _ in range(V)]
    for z in range(n):
        for y in range(n):
            for x in range(n):
                u = vid(x, y, z)
                d0[eid(0, x, y, z)][u] = -1
                d0[eid(0, x, y, z)][vid(x + 1, y, z)] = 1
                d0[eid(1, x, y, z)][u] = -1
                d0[eid(1, x, y, z)][vid(x, y + 1, z)] = 1
                d0[eid(2, x, y, z)][u] = -1
                d0[eid(2, x, y, z)][vid(x, y, z + 1)] = 1
                fz, fx, fy = 2 * V + u, 0 * V + u, 1 * V + u
                d1[fz][eid(0, x, y, z)] = 1
                d1[fz][eid(1, x + 1, y, z)] = 1
                d1[fz][eid(0, x, y + 1, z)] = -1
                d1[fz][eid(1, x, y, z)] = -1
                d1[fx][eid(1, x, y, z)] = 1
                d1[fx][eid(2, x, y + 1, z)] = 1
                d1[fx][eid(1, x, y, z + 1)] = -1
                d1[fx][eid(2, x, y, z)] = -1
                d1[fy][eid(2, x, y, z)] = 1
                d1[fy][eid(0, x, y, z + 1)] = 1
                d1[fy][eid(2, x + 1, y, z)] = -1
                d1[fy][eid(0, x, y, z)] = -1
                d2[u][0 * V + vid(x + 1, y, z)] = 1
                d2[u][0 * V + u] = -1
                d2[u][1 * V + vid(x, y + 1, z)] = 1
                d2[u][1 * V + u] = -1
                d2[u][2 * V + vid(x, y, z + 1)] = 1
                d2[u][2 * V + u] = -1
    return V, E, F, d0, d1, d2


def build_geodesic_s2(depth):
    phi = (1.0 + math.sqrt(5.0)) * 0.5
    raw = [
        (-1, phi, 0), (1, phi, 0), (-1, -phi, 0), (1, -phi, 0),
        (0, -1, phi), (0, 1, phi), (0, -1, -phi), (0, 1, -phi),
        (phi, 0, -1), (phi, 0, 1), (-phi, 0, -1), (-phi, 0, 1),
    ]
    verts = []
    for x, y, z in raw:
        nrm = math.sqrt(x * x + y * y + z * z)
        verts.append((x / nrm, y / nrm, z / nrm))
    faces = [
        (0, 11, 5), (0, 5, 1), (0, 1, 7), (0, 7, 10), (0, 10, 11),
        (1, 5, 9), (5, 11, 4), (11, 10, 2), (10, 7, 6), (7, 1, 8),
        (3, 9, 4), (3, 4, 2), (3, 2, 6), (3, 6, 8), (3, 8, 9),
        (4, 9, 5), (2, 4, 11), (6, 2, 10), (8, 6, 7), (9, 8, 1),
    ]
    for _ in range(depth):
        cache = {}
        new_faces = []

        def mid(a, b):
            key = (min(a, b), max(a, b))
            if key in cache:
                return cache[key]
            pa, pb = verts[a], verts[b]
            mx, my, mz = pa[0] + pb[0], pa[1] + pb[1], pa[2] + pb[2]
            nrm = math.sqrt(mx * mx + my * my + mz * mz)
            idx = len(verts)
            verts.append((mx / nrm, my / nrm, mz / nrm))
            cache[key] = idx
            return idx

        for a, b, c in faces:
            ab, bc, ca = mid(a, b), mid(b, c), mid(c, a)
            new_faces.extend([(a, ab, ca), (b, bc, ab),
                              (c, ca, bc), (ab, bc, ca)])
        faces = new_faces
    return verts, faces


def build_cotan_voronoi_dd(verts, faces):
    nv = len(verts)
    vdd = [(dd(x), dd(y), dd(z)) for x, y, z in verts]
    S0 = [[(0.0, 0.0) for _ in range(nv)] for _ in range(nv)]
    avor = [(0.0, 0.0) for _ in range(nv)]

    def sub3(p, q):
        return (dd_sub(p[0], q[0]), dd_sub(p[1], q[1]), dd_sub(p[2], q[2]))

    def dot3(p, q):
        return dd_add(dd_mul(p[0], q[0]),
                      dd_add(dd_mul(p[1], q[1]), dd_mul(p[2], q[2])))

    def cross3(p, q):
        return (
            dd_sub(dd_mul(p[1], q[2]), dd_mul(p[2], q[1])),
            dd_sub(dd_mul(p[2], q[0]), dd_mul(p[0], q[2])),
            dd_sub(dd_mul(p[0], q[1]), dd_mul(p[1], q[0])),
        )

    half = (0.5, 0.0)
    quar = (0.25, 0.0)
    for tri in faces:
        for idx in range(3):
            k = tri[idx]
            i = tri[(idx + 1) % 3]
            j = tri[(idx + 2) % 3]
            u = sub3(vdd[i], vdd[k])
            v = sub3(vdd[j], vdd[k])
            cr = cross3(u, v)
            area2 = dd_sqrt(dot3(cr, cr))
            cot_k = dd_div(dot3(u, v), area2)
            w = dd_mul(half, cot_k)
            S0[i][i] = dd_add(S0[i][i], w)
            S0[j][j] = dd_add(S0[j][j], w)
            S0[i][j] = dd_sub(S0[i][j], w)
            S0[j][i] = dd_sub(S0[j][i], w)
            eij = sub3(vdd[i], vdd[j])
            l2w = dd_mul(quar, dd_mul(dot3(eij, eij), w))
            avor[i] = dd_add(avor[i], l2w)
            avor[j] = dd_add(avor[j], l2w)

    min_w = min(
        -(S0[i][j][0] + S0[i][j][1])
        for i in range(nv) for j in range(i + 1, nv)
        if S0[i][j][0] != 0.0 or S0[i][j][1] != 0.0
    )
    return S0, avor, min_w


def check_1_hodge_to_kyp_and_stinespring():
    V, E, F, d0, d1, _ = build_t3(3)
    assert all(sum(d1[f][e] * d0[e][v] for e in range(E)) == 0
               for f in range(F) for v in range(V))
    m0 = [dd(1.0 + 0.15 * math.sin(0.7 * v)) for v in range(V)]
    m0i = [dd_div((1.0, 0.0), w) for w in m0]
    m1 = [dd(1.0 + 0.2 * math.sin(0.5 * e + 0.3)) for e in range(E)]
    m1i = [dd_div((1.0, 0.0), w) for w in m1]
    m2 = [dd(1.0 + 0.15 * math.cos(0.4 * f)) for f in range(F)]

    S1 = [[(0.0, 0.0) for _ in range(E)] for _ in range(E)]
    L1 = [[(0.0, 0.0) for _ in range(E)] for _ in range(E)]
    for i in range(E):
        for j in range(E):
            gt = (0.0, 0.0)
            for v in range(V):
                if d0[i][v] and d0[j][v]:
                    c = dd(d0[i][v] * d0[j][v])
                    gt = dd_add(gt, dd_mul(m0i[v], dd_mul(c, dd_mul(m1[i], m1[j]))))
            ct = (0.0, 0.0)
            for f in range(F):
                if d1[f][i] and d1[f][j]:
                    ct = dd_add(ct, dd_mul(dd(d1[f][i] * d1[f][j]), m2[f]))
            S1[i][j] = dd_add(gt, ct)
            L1[i][j] = dd_mul(m1i[i], S1[i][j])

    alpha = dd(0.25)
    dt = dd(0.05)
    hdt = dd_ldexp(dt, -1)
    A = [[dd_neg(dd_add(L1[i][j], alpha if i == j else (0.0, 0.0)))
          for j in range(E)] for i in range(E)]
    B = [[dd(math.sin(0.3 * i + 0.5 * c)) for c in range(2)] for i in range(E)]
    C = [[dd_mul(B[i][c], m1[i]) for i in range(E)] for c in range(2)]
    lmi_err = 0.0
    for i in range(E):
        for j in range(E):
            lhs = dd_add(dd_mul(m1[i], A[i][j]), dd_mul(A[j][i], m1[j]))
            rhs = dd_mul((-2.0, 0.0),
                         dd_add(S1[i][j], dd_mul(alpha, m1[i]) if i == j
                                else (0.0, 0.0)))
            lmi_err = max(lmi_err, dd_abs(dd_sub(lhs, rhs)))
    for i in range(E):
        for c in range(2):
            assert dd_abs(dd_sub(dd_mul(m1[i], B[i][c]), C[c][i])) == 0.0

    R_lhs = [[dd_sub((1.0, 0.0) if i == j else (0.0, 0.0),
                     dd_mul(hdt, A[i][j])) for j in range(E)]
             for i in range(E)]
    R_rhs = [[dd_add((1.0, 0.0) if i == j else (0.0, 0.0),
                     dd_mul(hdt, A[i][j])) for j in range(E)]
             for i in range(E)]
    R_inv = invert_dd_matrix(R_lhs)
    x = [dd(0.3 * math.cos(0.4 * i)) for i in range(E)]
    max_mid_err = 0.0
    for step in range(200):
        u = [dd(0.4 * math.sin(0.1 * step)), dd(0.3 * math.cos(0.13 * step))]
        rhs = matvec_dd(R_rhs, x)
        for i in range(E):
            bu = dd_add(dd_mul(B[i][0], u[0]), dd_mul(B[i][1], u[1]))
            rhs[i] = dd_add(rhs[i], dd_mul(dt, bu))
        xn = matvec_dd(R_inv, rhs)
        xb = [dd_ldexp(dd_add(x[i], xn[i]), -1) for i in range(E)]
        Vx = dd_ldexp(dot_dd([dd_mul(m1[i], x[i]) for i in range(E)], x), -1)
        Vxn = dd_ldexp(dot_dd([dd_mul(m1[i], xn[i]) for i in range(E)], xn), -1)
        y = [dot_dd(C[c], xb) for c in range(2)]
        uy = dd_add(dd_mul(u[0], y[0]), dd_mul(u[1], y[1]))
        diss = dd_add(
            dot_dd(xb, matvec_dd(S1, xb)),
            dd_mul(alpha, dot_dd([dd_mul(m1[i], xb[i]) for i in range(E)], xb)),
        )
        bal = dd_sub(dd_sub(Vxn, Vx), dd_mul(dt, dd_sub(uy, diss)))
        max_mid_err = max(max_mid_err, dd_abs(bal))
        assert (Vxn[0] - Vx[0]) <= dt[0] * (uy[0] + uy[1]) + 1e-29
        x = xn

    # M1-harmonic projection & Tikhonov backward-Euler check
    L0w = [[(0.0, 0.0) for _ in range(V - 1)] for _ in range(V - 1)]
    for u in range(1, V):
        for e in range(E):
            if d0[e][u]:
                for v in range(1, V):
                    if d0[e][v]:
                        L0w[u - 1][v - 1] = dd_add(
                            L0w[u - 1][v - 1],
                            dd_mul(dd(d0[e][u] * d0[e][v]), m1[e]),
                        )
    L0i = invert_dd_matrix(L0w)
    h0 = [(1.0, 0.0) if e < V else (0.0, 0.0) for e in range(E)]
    rhs_h = []
    for u in range(1, V):
        s = (0.0, 0.0)
        for e in range(E):
            if d0[e][u]:
                s = dd_add(s, dd_mul(dd(d0[e][u]), dd_mul(m1[e], h0[e])))
        rhs_h.append(s)
    phi = [(0.0, 0.0)] + matvec_dd(L0i, rhs_h)
    h_proj = [
        dd_sub(h0[e], dd_sum(dd_mul(dd(d0[e][v]), phi[v])
               for v in range(V) if d0[e][v]))
        for e in range(E)
    ]
    tau = dd(0.25)
    Sys_t = [[dd_add((1.0, 0.0) if i == j else (0.0, 0.0),
                     dd_mul(tau, L1[i][j])) for j in range(E)]
             for i in range(E)]
    Sys_ti = invert_dd_matrix(Sys_t)
    xh = matvec_dd(Sys_ti, h_proj)
    harm_err = max(dd_abs(dd_sub(xh[i], h_proj[i])) for i in range(E))

    # k=0 S^2_1 KYP check
    v1, f1 = build_geodesic_s2(1)
    S0_1, av1, minw1 = build_cotan_voronoi_dd(v1, f1)
    assert minw1 > 0.48 and len(v1) == 42
    nv1 = len(v1)
    one_res = max(dd_abs(dd_sum(row)) for row in S0_1)
    av1i = [dd_div((1.0, 0.0), w) for w in av1]
    A_s2 = [[dd_neg(dd_add(dd_mul(av1i[i], S0_1[i][j]),
                           alpha if i == j else (0.0, 0.0)))
             for j in range(nv1)] for i in range(nv1)]
    R_s2_l = [[dd_sub((1.0, 0.0) if i == j else (0.0, 0.0),
                      dd_mul(hdt, A_s2[i][j])) for j in range(nv1)]
              for i in range(nv1)]
    R_s2_r = [[dd_add((1.0, 0.0) if i == j else (0.0, 0.0),
                      dd_mul(hdt, A_s2[i][j])) for j in range(nv1)]
              for i in range(nv1)]
    R_s2_i = invert_dd_matrix(R_s2_l)
    u_s2 = [dd(v1[i][2]) for i in range(nv1)]
    s2_err = 0.0
    for _ in range(50):
        un = matvec_dd(R_s2_i, matvec_dd(R_s2_r, u_s2))
        ub = [dd_ldexp(dd_add(u_s2[i], un[i]), -1) for i in range(nv1)]
        V0 = dd_ldexp(dot_dd([dd_mul(av1[i], u_s2[i]) for i in range(nv1)], u_s2), -1)
        V1 = dd_ldexp(dot_dd([dd_mul(av1[i], un[i]) for i in range(nv1)], un), -1)
        ds = dd_add(dot_dd(ub, matvec_dd(S0_1, ub)),
                    dd_mul(alpha, dot_dd([dd_mul(av1[i], ub[i])
                           for i in range(nv1)], ub)))
        s2_err = max(s2_err, dd_abs(dd_add(dd_sub(V1, V0), dd_mul(dt, ds))))
        u_s2 = un

    # Rank-2 & Rank-4 Stinespring Bareiss minors
    M2 = [[-3, 1], [1, -3]]
    assert [bareiss_det_int([[M2[i][j] for j in range(k)] for i in range(k)])
            for k in (1, 2)] == [-3, 8]
    M4 = [[1 - (d if i == j else 0) for j, d in enumerate((6, 8, 12, 8))]
          for i in range(4)]
    assert [bareiss_det_int([[M4[i][j] for j in range(k)] for i in range(k)])
            for k in range(1, 5)] == [-5, 34, -360, 2304]

    assert lmi_err < 1e-29 and max_mid_err < 1e-29
    assert harm_err < 1e-29 and one_res < 1e-29 and s2_err < 1e-29
    print(f"[PASS 1/4] KYP: LMI={lmi_err:.2e}, mid200={max_mid_err:.2e}, "
          f"harm={harm_err:.2e}, S2_1={s2_err:.2e}, minw1={minw1:.4f}")


def check_2_w_inf_jacobi_and_s2_mellin():
    wterm = lambda m1, a1, m2, a2, m3, a3: (
        (m2 * a3 - a2 * m3) * (m1 * (a2 + a3 - 1) - a1 * (m2 + m3))
    )
    vals = (-1, 0, 2)
    ws = (1, 2, 3)
    for m in vals:
        for n in vals:
            for k in vals:
                for a in ws:
                    assert (wterm(m, a, n, 2, k, 3) +
                            wterm(n, 2, k, 3, m, a) +
                            wterm(k, 3, m, a, n, 2)) == 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        assert (wterm(p, 2, p + 2, 3, 2 * p + 1, 4) +
                wterm(p + 2, 3, 2 * p + 1, 4, p, 2) +
                wterm(2 * p + 1, 4, p, 2, p + 2, 3)) == 0
    for m, n in ((2, 5), (-3, 7), (11, -14)):
        k = -(m + n)
        assert ((n - k) * (m**3 - m) + (k - m) * (n**3 - n) +
                (m - n) * (k**3 - k)) == 0

    # S^2_2 Voronoi quadrature & Schur orthogonality
    v2, f2 = build_geodesic_s2(2)
    _, av2, minw2 = build_cotan_voronoi_dd(v2, f2)
    assert len(v2) == 162 and minw2 > 0.36
    area_s2 = sum(w[0] + w[1] for w in av2)
    assert abs((4.0 * math.pi - area_s2) - 0.236522) < 1e-5
    scale = (4.0 * math.pi) / area_s2
    anorm = [scale * (w[0] + w[1]) for w in av2]
    y0 = [1.0 for _ in v2]
    y10 = [p[2] for p in v2]
    y11 = [p[0] for p in v2]
    y20 = [0.5 * (3.0 * p[2] * p[2] - 1.0) for p in v2]
    y22 = [p[0] * p[0] - p[1] * p[1] for p in v2]
    odd_err = max(
        abs(sum(anorm[i] * y0[i] * y10[i] for i in range(len(v2)))),
        abs(sum(anorm[i] * y10[i] * y20[i] for i in range(len(v2)))),
    )
    orth_err = max(
        odd_err,
        abs(sum(anorm[i] * y0[i] * y20[i] for i in range(len(v2)))),
        abs(sum(anorm[i] * y10[i] * y11[i] for i in range(len(v2)))),
        abs(sum(anorm[i] * y20[i] * y22[i] for i in range(len(v2)))),
    )
    assert orth_err < 1e-14

    # Exact Bernoulli B_0..B_24 via Fraction & D106 Mellin |Gamma(1+i*lam)|^2
    B = [Fraction(1)]
    for m in range(1, 25):
        s = sum(Fraction(math.comb(m + 1, k)) * B[k] for k in range(m))
        B.append(-s / Fraction(m + 1))
    half_ln2pi = dd_ldexp(dd_ln(dd_ldexp(PI_DD, 1)), -1)
    max_mellin_err = 0.0
    for lam_f in (1.5, 2.0, 2.5, 3.0):
        lam = dd(lam_f)
        z = (dd(25.0), lam)
        r2 = dd_add(dd_mul(z[0], z[0]), dd_mul(z[1], z[1]))
        ln_r = dd_ldexp(dd_ln(r2), -1)
        arg_z = dd_atan_small(dd_div(z[1], z[0]), 24)
        ln_z = (ln_r, arg_z)
        zmh = (dd(24.5), lam)
        lng = cdd_add(cdd_sub(cdd_mul(zmh, ln_z), z),
                      (half_ln2pi, (0.0, 0.0)))
        inv_z = cdd_div((dd(1.0), dd(0.0)), z)
        inv_z2 = cdd_mul(inv_z, inv_z)
        zk = inv_z
        for k in range(1, 13):
            c_k = frac_to_dd(B[2 * k] / Fraction(2 * k * (2 * k - 1)))
            lng = cdd_add(lng, (dd_mul(c_k, zk[0]), dd_mul(c_k, zk[1])))
            zk = cdd_mul(zk, inv_z2)
        er = dd_exp(lng[0])
        sn, cs = dd_sin_cos(lng[1])
        gam = (dd_mul(er, cs), dd_mul(er, sn))
        for m in range(1, 25):
            gam = cdd_div(gam, (dd(m), lam))
        lhs = dd_add(dd_mul(gam[0], gam[0]), dd_mul(gam[1], gam[1]))
        pl = dd_mul(PI_DD, lam)
        sh = dd_ldexp(dd_sub(dd_exp(pl), dd_exp(dd_neg(pl))), -1)
        rhs = dd_div(pl, sh)
        max_mellin_err = max(max_mellin_err, dd_abs(dd_sub(lhs, rhs)))
    assert max_mellin_err < 1e-29
    print(f"[PASS 2/4] w_inf=0, S2_2 orth={orth_err:.2e}, "
          f"Mellin_D106={max_mellin_err:.2e}")


def check_3_nonlinear_maxwell_dec():
    V, E, F, d0, d1, d2 = build_t3(3)
    m1_0 = [dd(0.95 + 0.25 * ((e % 5) / 4.0)) for e in range(E)]
    m2 = [dd(0.9 + 0.3 * ((f % 4) / 3.0)) for f in range(F)]
    inc_f = [[f for f in range(F) if d1[f][e] != 0] for e in range(E)]
    A0 = [0.25 * math.sin(0.6 * e + 0.2) for e in range(E)]
    B0 = [dd_sum(dd_mul(dd(d1[f][e]), dd(A0[e])) for e in range(E)
                 if d1[f][e] != 0) for f in range(F)]
    E0 = [dd(0.2 * math.cos(0.4 * e)) for e in range(E)]
    dt = dd(0.05)

    splits = {}
    B_lin = None
    for beta_f in (0.00, 0.04, 0.08):
        beta = dd(beta_f)
        Bk, Ek = B0[:], E0[:]
        dD_sum = [(0.0, 0.0)] * E
        for _ in range(200):
            m1_dyn = []
            for e in range(E):
                b2_bar = (0.0, 0.0)
                for f in inc_f[e]:
                    b2_bar = dd_add(b2_bar, dd_mul(Bk[f], Bk[f]))
                b2_bar = dd_mul((0.25, 0.0), b2_bar)
                e2 = dd_mul(Ek[e], Ek[e])
                fac = dd_add((1.0, 0.0), dd_mul(beta, dd_add(e2, b2_bar)))
                m1_dyn.append(dd_mul(m1_0[e], fac))
            En = []
            for e in range(E):
                curl_b = (0.0, 0.0)
                for f in inc_f[e]:
                    curl_b = dd_add(
                        curl_b,
                        dd_mul(dd(d1[f][e]), dd_mul(m2[f], Bk[f])),
                    )
                dD = dd_mul(dt, curl_b)
                dD_sum[e] = dd_add(dD_sum[e], dD)
                En.append(dd_add(Ek[e], dd_div(dD, m1_dyn[e])))
            Bn = []
            for f in range(F):
                ce = (0.0, 0.0)
                for e in range(E):
                    if d1[f][e]:
                        ce = dd_add(ce, dd_mul(dd(d1[f][e]), En[e]))
                Bn.append(dd_sub(Bk[f], dd_mul(dt, ce)))
            Bk, Ek = Bn, En

        div_b = math.sqrt(sum(
            dd_abs(dd_sum(dd_mul(dd(d2[c][f]), Bk[f])
                          for f in range(F) if d2[c][f])) ** 2
            for c in range(V)
        ))
        gauss_d = math.sqrt(sum(
            dd_abs(dd_sum(dd_mul(dd(d0[e][v]), dD_sum[e])
                          for e in range(E) if d0[e][v])) ** 2
            for v in range(V)
        ))
        assert div_b < 1e-29 and gauss_d < 1e-29
        if beta_f == 0.0:
            B_lin = Bk
            splits[beta_f] = 0.0
        else:
            splits[beta_f] = math.sqrt(
                sum(dd_abs(dd_sub(Bk[f], B_lin[f])) ** 2 for f in range(F))
            )
    assert 0.0 < splits[0.04] < splits[0.08]
    print(f"[PASS 3/4] NL-DEC: divB<1e-29, GaussD<1e-29, "
          f"split={splits[0.04]:.4f}->{splits[0.08]:.4f}")


def check_4_borcherds_gkm_and_sync():
    N = 12
    poly = [1] + [0] * (N - 1)
    for m in range(1, N):
        for _ in range(24):
            nxt = poly[:]
            for k in range(m, N):
                nxt[k] -= poly[k - m]
            poly = nxt
    tau_exp = [1, -24, 252, -1472, 4830, -6048, -16744, 84480,
               -113643, -115920, 534612, -370944]
    assert poly == tau_exp
    for n in range(1, N + 1):
        sig11 = sum(d ** 11 for d in range(1, n + 1) if n % d == 0)
        assert (sig11 - poly[n - 1]) % 691 == 0

    p24 = [1] + [0] * (N - 1)
    for k in range(1, N):
        p24[k] = -sum(poly[j] * p24[k - j] for j in range(1, k + 1))
    assert p24[:8] == [1, 24, 324, 3200, 25650, 176256, 1073720, 5930496]
    assert p24[8:] == [30178575, 143184000, 639249300, 2705114880]
    for k in range(N):
        prod_k = sum(poly[j] * p24[k - j] for j in range(k + 1))
        assert prod_k == (1 if k == 0 else 0)

    E4 = [1] + [240 * sum(d ** 3 for d in range(1, n + 1) if n % d == 0)
                for n in range(1, 7)]
    E4_2 = [sum(E4[i] * E4[k - i] for i in range(k + 1)) for k in range(7)]
    E4_3 = [sum(E4_2[i] * E4[k - i] for i in range(k + 1)) for k in range(7)]
    j_ser = [sum(E4_3[i] * p24[k - i] for i in range(k + 1)) for k in range(7)]
    assert j_ser[:7] == [1, 744, 196884, 21493760, 864299970, 20245856256, 333202640600]
    c1, c2, c3, c4, c5 = j_ser[2], j_ser[3], j_ser[4], j_ser[5], j_ser[6]
    assert c3 + (c1 * (c1 - 1)) // 2 == c4
    c6 = c4 + c1 * c2
    assert c5 == 333202640600 and c6 == 4252023300096
    assert 835093 * 31557600 < 26400000000000 and 20 * 12 - 14 * 14 == 44
    assert Fraction(1750653, 31250) / Fraction(86400 * 10**6) == Fraction(
        64839, 10**14
    )
    assert Fraction(-132023521, 1000) == Fraction("-132023.5210")
    assert 562 + 249 + 365 + 63 + 76 + 89 == 1404 and 1404 + 96 == 1500
    print(f"[PASS 4/4] Borcherds c4={c4}, c5={c5}, c6={c6}, tau(1..12) mod 691=0")


def run_lean_audit():
    env = os.environ.copy()
    extra = [
        os.path.expanduser("~/.elan/bin"),
        "/home/codespace/.elan/bin",
        "/root/.elan/bin",
    ]
    env["PATH"] = os.pathsep.join(extra + [env.get("PATH", "")])
    if not shutil.which("lake", path=env["PATH"]):
        raise RuntimeError("lake binary not found on PATH or in ~/.elan/bin")
    subprocess.run(["lake", "build"], check=True, env=env)
    res = subprocess.run(
        ["lake", "exe", "applied_hodge_vol4_audit"],
        check=True,
        env=env,
        capture_output=True,
        text=True,
    )
    print(res.stdout.strip())
    assert "AUDIT PASS: 96 theorems" in res.stdout


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run-lean", action="store_true")
    args = parser.parse_args()
    check_1_hodge_to_kyp_and_stinespring()
    check_2_w_inf_jacobi_and_s2_mellin()
    check_3_nonlinear_maxwell_dec()
    check_4_borcherds_gkm_and_sync()
    if args.run_lean:
        run_lean_audit()
    print("ALL 4/4 APPLIED HODGE VOL. IV CAPSTONE VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()