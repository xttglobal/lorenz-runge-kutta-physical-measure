// Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
/* arb_itinerary.c -- second, independent engine for the certified itinerary of W^u(0)+ of the Lorenz
 * origin on {z = zsec}, downward crossings. Ball arithmetic: FLINT/arb. Nothing from CAPD is used.
 *
 * Integrator (written here): Taylor series of order N by the Lorenz recursion; a priori tube enclosure W
 * by the Picard inclusion X + [0,h] F(W1) subset W1; Lagrange remainder c_{N+1}(W) h^{N+1}; mean-value
 * form with the Jacobian of the Taylor polynomial (forward-mode AD of the recursion, over the hull X);
 * Lohner's QR representation  set = c + B r, r in a box R.
 *
 * Section (written here): on each step whose tube W meets {z = zsec}, [0,h] is cut into m pieces and
 * every piece is enclosed by the same mean-value Taylor form with tau a ball. A piece whose z-range
 * meets zsec must have z' of one sign on its enclosure; maximal runs of such pieces must have one sign;
 * a run of sign - entered from z > zsec and left at z < zsec is one downward crossing of every trajectory
 * of the set (z' < 0 wherever z = zsec, so at most one crossing per trajectory in the run, and exactly
 * one by the sides). Its hit enclosure is the hull of the (x,y) of the run's pieces.
 *
 * Step (i), independent version: isolating block in exact eigen-coordinates (a, b as balls built from
 * sqrt(121 + 40 (rho-1))), cone Q = diag(1, -q, -q), same checks as the CAPD program.
 *
 * usage: arb_itinerary rho_lo rho_hi zsec N h_inv m delta etas etaz q nret side pattern
 *   h = 1/h_inv (exact), m pieces per section step, pattern over {R,L,?} (R: y<x, L: y>x).
 * exit 0 and "CERTIFIED" iff the block check passes, nret downward hits are found and each passes
 * transversality (x y - beta zsec < 0 on the hit box) and its pattern letter.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <flint/arb.h>
#include <flint/arb_mat.h>

#define PREC 160
static slong N;
static arb_t RHO, BETA, SIG, ZSEC;

/* y = x with its radius enlarged to (1+f) rad(x) + 1e-30 */
static void inflate(arb_t y, const arb_t x, double f) {
  mag_t r, k; mag_init(r); mag_init(k);
  arb_set(y, x);
  mag_set_d(k, f);
  mag_mul(r, arb_radref(x), k);
  mag_set_d(k, 1e-30);
  mag_add(r, r, k);
  arb_add_error_mag(y, r);
  mag_clear(r); mag_clear(k);
}

/* vector field */
static void field(arb_ptr f, arb_srcptr x) {
  arb_t t; arb_init(t);
  arb_sub(f + 0, x + 1, x + 0, PREC); arb_mul(f + 0, f + 0, SIG, PREC);
  arb_mul(f + 1, RHO, x + 0, PREC); arb_sub(f + 1, f + 1, x + 1, PREC);
  arb_mul(t, x + 0, x + 2, PREC); arb_sub(f + 1, f + 1, t, PREC);
  arb_mul(f + 2, x + 0, x + 1, PREC); arb_mul(t, BETA, x + 2, PREC); arb_sub(f + 2, f + 2, t, PREC);
  arb_clear(t);
}

/* Taylor coefficients c[3k+i], k = 0..K, from x0; if D != NULL also D[9k+3i+j] = d c_{k,i} / d x0_j */
static void taylor(arb_ptr c, arb_ptr D, arb_srcptr x0, slong K) {
  arb_t s1, s2, t; arb_init(s1); arb_init(s2); arb_init(t);
  arb_ptr ds1 = _arb_vec_init(3), ds2 = _arb_vec_init(3);
  for (int i = 0; i < 3; i++) arb_set(c + i, x0 + i);
  if (D) { for (int i = 0; i < 9; i++) arb_zero(D + i); for (int i = 0; i < 3; i++) arb_one(D + 4 * i); }
  for (slong k = 0; k < K; k++) {
    arb_zero(s1); arb_zero(s2);
    for (slong j = 0; j <= k; j++) {
      arb_addmul(s1, c + 3 * j + 0, c + 3 * (k - j) + 2, PREC); /* x z */
      arb_addmul(s2, c + 3 * j + 0, c + 3 * (k - j) + 1, PREC); /* x y */
    }
    arb_ptr n = c + 3 * (k + 1), o = c + 3 * k;
    arb_sub(n + 0, o + 1, o + 0, PREC); arb_mul(n + 0, n + 0, SIG, PREC);
    arb_mul(n + 1, RHO, o + 0, PREC); arb_sub(n + 1, n + 1, o + 1, PREC); arb_sub(n + 1, n + 1, s1, PREC);
    arb_mul(t, BETA, o + 2, PREC); arb_sub(n + 2, s2, t, PREC);
    for (int i = 0; i < 3; i++) arb_div_ui(n + i, n + i, k + 1, PREC);
    if (D) {
      for (int d = 0; d < 3; d++) {
        arb_zero(ds1 + d); arb_zero(ds2 + d);
        for (slong j = 0; j <= k; j++) {
          arb_srcptr xj = c + 3 * j, xkj = c + 3 * (k - j);
          arb_srcptr Dxj = D + 9 * j, Dxkj = D + 9 * (k - j);
          arb_addmul(ds1 + d, Dxj + 0 * 3 + d, xkj + 2, PREC); arb_addmul(ds1 + d, xj + 0, Dxkj + 2 * 3 + d, PREC);
          arb_addmul(ds2 + d, Dxj + 0 * 3 + d, xkj + 1, PREC); arb_addmul(ds2 + d, xj + 0, Dxkj + 1 * 3 + d, PREC);
        }
        arb_ptr Dn = D + 9 * (k + 1), Do = D + 9 * k;
        arb_sub(Dn + 0 + d, Do + 3 + d, Do + 0 + d, PREC); arb_mul(Dn + 0 + d, Dn + 0 + d, SIG, PREC);
        arb_mul(Dn + 3 + d, RHO, Do + 0 + d, PREC); arb_sub(Dn + 3 + d, Dn + 3 + d, Do + 3 + d, PREC);
        arb_sub(Dn + 3 + d, Dn + 3 + d, ds1 + d, PREC);
        arb_mul(t, BETA, Do + 6 + d, PREC); arb_sub(Dn + 6 + d, ds2 + d, t, PREC);
        for (int i = 0; i < 3; i++) arb_div_ui(Dn + 3 * i + d, Dn + 3 * i + d, k + 1, PREC);
      }
    }
  }
  _arb_vec_clear(ds1, 3); _arb_vec_clear(ds2, 3);
  arb_clear(s1); arb_clear(s2); arb_clear(t);
}

/* enclosure of all solutions at times tau (a ball in [0,h]):
 * out = sum_k c_k(c) tau^k + (sum_k Dc_k(X) tau^k) B R + cN1(W) tau^{N+1};  also returns J = sum Dc_k tau^k */
static void enclose(arb_ptr out, arb_mat_t J, const arb_t tau, arb_srcptr cc, arb_srcptr DX, arb_srcptr cW,
                    const arb_mat_t B, arb_srcptr R) {
  arb_t p; arb_init(p);
  arb_mat_t Jl, M; arb_mat_init(Jl, 3, 3); arb_mat_init(M, 3, 3);
  arb_one(p);
  for (int i = 0; i < 3; i++) arb_zero(out + i);
  arb_mat_zero(Jl);
  for (slong k = 0; k <= N; k++) {
    for (int i = 0; i < 3; i++) {
      arb_addmul(out + i, cc + 3 * k + i, p, PREC);
      for (int j = 0; j < 3; j++) arb_addmul(arb_mat_entry(Jl, i, j), DX + 9 * k + 3 * i + j, p, PREC);
    }
    arb_mul(p, p, tau, PREC);
  }
  for (int i = 0; i < 3; i++) arb_addmul(out + i, cW + 3 * (N + 1) + i, p, PREC);
  arb_mat_mul(M, Jl, B, PREC);
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) arb_addmul(out + i, arb_mat_entry(M, i, j), R + j, PREC);
  if (J) arb_mat_set(J, M);
  arb_mat_clear(Jl); arb_mat_clear(M); arb_clear(p);
}

/* Lohner normalisation: set  v + M R  ->  c + B R' with c, B exact (B from QR of mid(M), columns ordered) */
static int lohner(arb_ptr c, arb_mat_t B, arb_ptr R, arb_srcptr v, const arb_mat_t M) {
  double A[3][3], Q[3][3], w[3];
  int perm[3] = {0, 1, 2};
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) A[i][j] = arf_get_d(arb_midref(arb_mat_entry(M, i, j)), ARF_RND_NEAR);
  for (int j = 0; j < 3; j++) {
    double nrm = 0; for (int i = 0; i < 3; i++) nrm += A[i][j] * A[i][j];
    w[j] = nrm * (mag_get_d(arb_radref(R + j)) + fabs(arf_get_d(arb_midref(R + j), ARF_RND_NEAR)) + 1e-300);
  }
  for (int a = 0; a < 3; a++) for (int b = a + 1; b < 3; b++) if (w[perm[b]] > w[perm[a]]) { int t = perm[a]; perm[a] = perm[b]; perm[b] = t; }
  for (int jj = 0; jj < 3; jj++) { /* modified Gram-Schmidt on permuted columns */
    double v2[3]; for (int i = 0; i < 3; i++) v2[i] = A[i][perm[jj]];
    for (int pass = 0; pass < 2; pass++)
      for (int kk = 0; kk < jj; kk++) {
        double d = 0; for (int i = 0; i < 3; i++) d += Q[i][kk] * v2[i];
        for (int i = 0; i < 3; i++) v2[i] -= d * Q[i][kk];
      }
    double nrm = sqrt(v2[0] * v2[0] + v2[1] * v2[1] + v2[2] * v2[2]);
    if (!(nrm > 0)) { /* degenerate column: complete with a unit vector */
      for (int e = 0; e < 3 && !(nrm > 0.5); e++) {
        for (int i = 0; i < 3; i++) v2[i] = (i == e);
        for (int kk = 0; kk < jj; kk++) {
          double d = 0; for (int i = 0; i < 3; i++) d += Q[i][kk] * v2[i];
          for (int i = 0; i < 3; i++) v2[i] -= d * Q[i][kk];
        }
        nrm = sqrt(v2[0] * v2[0] + v2[1] * v2[1] + v2[2] * v2[2]);
      }
    }
    for (int i = 0; i < 3; i++) Q[i][jj] = v2[i] / nrm;
  }
  arb_mat_t Bi, K; arb_mat_init(Bi, 3, 3); arb_mat_init(K, 3, 3);
  for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) arb_set_d(arb_mat_entry(B, i, j), Q[i][j]);
  if (!arb_mat_inv(Bi, B, PREC)) { arb_mat_clear(Bi); arb_mat_clear(K); return 0; }
  arb_ptr d = _arb_vec_init(3), Rn = _arb_vec_init(3);
  for (int i = 0; i < 3; i++) { arb_set(c + i, v + i); arb_get_mid_arb(c + i, c + i); arb_sub(d + i, v + i, c + i, PREC); }
  arb_mat_mul(K, Bi, M, PREC);
  for (int i = 0; i < 3; i++) {
    arb_zero(Rn + i);
    for (int j = 0; j < 3; j++) { arb_addmul(Rn + i, arb_mat_entry(K, i, j), R + j, PREC); arb_addmul(Rn + i, arb_mat_entry(Bi, i, j), d + j, PREC); }
  }
  _arb_vec_set(R, Rn, 3);
  _arb_vec_clear(d, 3); _arb_vec_clear(Rn, 3);
  arb_mat_clear(Bi); arb_mat_clear(K);
  return 1;
}

static void pr(const char *name, const arb_t x) { printf("%s=", name); arb_printn(x, 17, ARB_STR_MORE); }

int main(int argc, char **argv) {
  if (argc != 14) { fprintf(stderr, "usage: rho_lo rho_hi zsec N h_inv m delta etas etaz q nret side pattern\n"); return 2; }
  arb_init(RHO); arb_init(BETA); arb_init(SIG); arb_init(ZSEC);
  { arb_t a, b; arb_init(a); arb_init(b); arb_set_str(a, argv[1], PREC); arb_set_str(b, argv[2], PREC); arb_union(RHO, a, b, PREC); arb_clear(a); arb_clear(b); }
  arb_set_ui(BETA, 8); arb_div_ui(BETA, BETA, 3, PREC); arb_set_ui(SIG, 10);
  arb_set_str(ZSEC, argv[3], PREC);
  N = atol(argv[4]);
  arb_t h; arb_init(h); arb_one(h); arb_div_ui(h, h, atol(argv[5]), PREC);  /* 1/h_inv: exact for powers of two */
  int m = atoi(argv[6]);
  arb_t delta, etas, etaz, q; arb_init(delta); arb_init(etas); arb_init(etaz); arb_init(q);
  arb_set_str(delta, argv[7], PREC); arb_set_str(etas, argv[8], PREC); arb_set_str(etaz, argv[9], PREC); arb_set_str(q, argv[10], PREC);
  /* use exact midpoints for the block sizes (decimal strings are not dyadic) */
  arb_get_mid_arb(delta, delta); arb_get_mid_arb(etas, etas); arb_get_mid_arb(etaz, etaz); arb_get_mid_arb(q, q);
  int nret = atoi(argv[11]), side = atoi(argv[12]);
  const char *pattern = argv[13];
  printf("arb engine: rho="); arb_printn(RHO, 20, 0); printf(" zsec=%s N=%ld h=1/%s m=%d delta=%s etas=%s etaz=%s q=%s nret=%d side=%d pattern=%s prec=%d\n",
         argv[3], N, argv[5], m, argv[7], argv[8], argv[9], argv[10], nret, side, pattern, PREC);

  /* ---------------- step (i): block in exact eigen-coordinates ---------------- */
  arb_t T, a, b, l1, l2, t1, t2;
  arb_init(T); arb_init(a); arb_init(b); arb_init(l1); arb_init(l2); arb_init(t1); arb_init(t2);
  arb_sub_ui(T, RHO, 1, PREC); arb_mul_ui(T, T, 40, PREC); arb_add_ui(T, T, 121, PREC); arb_sqrt(T, T, PREC);
  arb_add_ui(a, T, 9, PREC); arb_div_ui(a, a, 20, PREC);           /* (lambda1 + sigma)/sigma */
  arb_neg(b, T); arb_add_ui(b, b, 9, PREC); arb_div_ui(b, b, 20, PREC);  /* (lambda2 + sigma)/sigma */
  arb_mat_t P, Pi, Mm, L, DF, A, Q, C, At;
  arb_mat_init(P, 3, 3); arb_mat_init(Pi, 3, 3); arb_mat_init(Mm, 3, 3); arb_mat_init(L, 3, 3);
  arb_mat_init(DF, 3, 3); arb_mat_init(A, 3, 3); arb_mat_init(Q, 3, 3); arb_mat_init(C, 3, 3); arb_mat_init(At, 3, 3);
  arb_one(arb_mat_entry(P, 0, 0)); arb_one(arb_mat_entry(P, 0, 1)); arb_set(arb_mat_entry(P, 1, 0), a); arb_set(arb_mat_entry(P, 1, 1), b);
  arb_one(arb_mat_entry(P, 2, 2));
  arb_mat_inv(Pi, P, PREC);
  arb_neg(arb_mat_entry(Mm, 0, 0), SIG); arb_set(arb_mat_entry(Mm, 0, 1), SIG); arb_set(arb_mat_entry(Mm, 1, 0), RHO);
  arb_set_si(arb_mat_entry(Mm, 1, 1), -1); arb_neg(arb_mat_entry(Mm, 2, 2), BETA);
  arb_mat_mul(L, Pi, Mm, PREC); arb_mat_mul(L, L, P, PREC);   /* linear part in (u,s,z) */
  printf("L = "); arb_mat_printd(L, 10);
  arb_t U, S, Z; arb_init(U); arb_init(S); arb_init(Z);
  arb_zero(U); arb_add_error(U, delta); arb_zero(S); arb_add_error(S, etas); arb_zero(Z); arb_add_error(Z, etaz);
  /* G(u,s,z) = L (u,s,z) + Pi (0, -x z, x y) with x = u + s, y = a u + b s */
  int blockok = 1;
  arb_ptr g = _arb_vec_init(3), uu = _arb_vec_init(3), xyz = _arb_vec_init(3), nl = _arb_vec_init(3);
#define EVALG(u_, s_, z_) do { arb_set(uu + 0, u_); arb_set(uu + 1, s_); arb_set(uu + 2, z_);                 \
    arb_add(xyz + 0, uu + 0, uu + 1, PREC); arb_mul(xyz + 1, a, uu + 0, PREC); arb_addmul(xyz + 1, b, uu + 1, PREC); \
    arb_zero(nl + 0); arb_mul(nl + 1, xyz + 0, uu + 2, PREC); arb_neg(nl + 1, nl + 1);                            \
    arb_mul(nl + 2, xyz + 0, xyz + 1, PREC);                                                                       \
    for (int i_ = 0; i_ < 3; i_++) { arb_zero(g + i_); for (int j_ = 0; j_ < 3; j_++) {                           \
      arb_addmul(g + i_, arb_mat_entry(L, i_, j_), uu + j_, PREC); arb_addmul(g + i_, arb_mat_entry(Pi, i_, j_), nl + j_, PREC); } } } while (0)
  arb_t negx; arb_init(negx);
  EVALG(U, etas, Z); pr("s' on s=+etas", g + 1); printf("\n"); blockok &= arb_is_negative(g + 1);
  arb_neg(negx, etas); EVALG(U, negx, Z); pr("s' on s=-etas", g + 1); printf("\n"); blockok &= arb_is_positive(g + 1);
  EVALG(U, S, etaz); pr("z' on z=+etaz", g + 2); printf("\n"); blockok &= arb_is_negative(g + 2);
  arb_neg(negx, etaz); EVALG(U, S, negx); pr("z' on z=-etaz", g + 2); printf("\n"); blockok &= arb_is_positive(g + 2);
  EVALG(delta, S, Z); pr("u' on u=+delta", g + 0); printf("\n"); blockok &= arb_is_positive(g + 0);
  arb_neg(negx, delta); EVALG(negx, S, Z); pr("u' on u=-delta", g + 0); printf("\n"); blockok &= arb_is_negative(g + 0);
  /* DG over B = Pi DF(X) P */
  arb_t X, Y; arb_init(X); arb_init(Y);
  arb_add(X, U, S, PREC); arb_mul(Y, a, U, PREC); arb_addmul(Y, b, S, PREC);
  arb_neg(arb_mat_entry(DF, 0, 0), SIG); arb_set(arb_mat_entry(DF, 0, 1), SIG);
  arb_sub(arb_mat_entry(DF, 1, 0), RHO, Z, PREC); arb_set_si(arb_mat_entry(DF, 1, 1), -1); arb_neg(arb_mat_entry(DF, 1, 2), X);
  arb_set(arb_mat_entry(DF, 2, 0), Y); arb_set(arb_mat_entry(DF, 2, 1), X); arb_neg(arb_mat_entry(DF, 2, 2), BETA);
  arb_mat_mul(A, Pi, DF, PREC); arb_mat_mul(A, A, P, PREC);
  arb_one(arb_mat_entry(Q, 0, 0)); arb_neg(arb_mat_entry(Q, 1, 1), q); arb_neg(arb_mat_entry(Q, 2, 2), q);
  arb_mat_transpose(At, A);
  { arb_mat_t C1, C2; arb_mat_init(C1, 3, 3); arb_mat_init(C2, 3, 3);
    arb_mat_mul(C1, Q, A, PREC); arb_mat_mul(C2, At, Q, PREC); arb_mat_add(C, C1, C2, PREC);
    arb_mat_clear(C1); arb_mat_clear(C2); }
  for (int i = 0; i < 3; i++) {
    arb_t off, ab; arb_init(off); arb_init(ab);
    for (int j = 0; j < 3; j++) if (j != i) { arb_abs(ab, arb_mat_entry(C, i, j)); arb_add(off, off, ab, PREC); }
    arb_sub(off, arb_mat_entry(C, i, i), off, PREC);
    printf("Gershgorin row %d: ", i); arb_printn(off, 12, 0); printf("\n");
    blockok &= arb_is_positive(off);
    arb_clear(off); arb_clear(ab);
  }
  { arb_t qq; arb_init(qq); arb_sub_ui(qq, q, 1, PREC); blockok &= arb_is_nonnegative(qq); arb_clear(qq); }
  printf("BLOCK %s\n", blockok ? "OK" : "FAILED");
  if (!blockok) { printf("NOT CERTIFIED: block check failed\n"); return 1; }

  /* initial set: face {u = side delta}: c = side*delta*(1, a, 0), B = P (columns u, s, z), R = (0, S, Z) */
  arb_ptr c = _arb_vec_init(3), R = _arb_vec_init(3);
  arb_mat_t Bm; arb_mat_init(Bm, 3, 3);
  arb_mul_si(c + 0, delta, side, PREC); arb_mul(c + 1, a, c + 0, PREC); arb_zero(c + 2);
  arb_mat_set(Bm, P);
  arb_zero(R + 0); arb_set(R + 1, S); arb_set(R + 2, Z);
  {
    arb_ptr hull = _arb_vec_init(3);
    for (int i = 0; i < 3; i++) { arb_set(hull + i, c + i); for (int j = 0; j < 3; j++) arb_addmul(hull + i, arb_mat_entry(Bm, i, j), R + j, PREC); }
    printf("initial face D hull: "); for (int i = 0; i < 3; i++) { arb_printn(hull + i, 17, 0); printf(" "); } printf("\n");
    _arb_vec_clear(hull, 3);
  }

  /* ---------------- step (ii): integration ---------------- */
  arb_ptr cc = _arb_vec_init(3 * (N + 2)), DX = _arb_vec_init(9 * (N + 2)), cW = _arb_vec_init(3 * (N + 2));
  arb_ptr Xh = _arb_vec_init(3), F = _arb_vec_init(3), W = _arb_vec_init(3), W1 = _arb_vec_init(3), Wn = _arb_vec_init(3);
  arb_ptr enc = _arb_vec_init(3), v = _arb_vec_init(3);
  arb_mat_t Mj; arb_mat_init(Mj, 3, 3);
  arb_t t, hh, H01, tau, ta, tb, zd, tmp, runx, runy, runt;
  arb_init(t); arb_init(hh); arb_init(H01); arb_init(tau); arb_init(ta); arb_init(tb); arb_init(zd); arb_init(tmp);
  arb_init(runx); arb_init(runy); arb_init(runt);
  arb_zero(t);
  int cur_side = -2;   /* sign of z - zsec on the current set: +1, -1 */
  int in_run = 0, run_sign = 0, run_prev = 0, hits = 0, ok = 1;
  long steps = 0; char fail[256] = "";
  arb_sub(tmp, c + 2, ZSEC, PREC); cur_side = arb_is_negative(tmp) ? -1 : arb_is_positive(tmp) ? 1 : 0;
  if (cur_side == 0) { printf("NOT CERTIFIED: initial set meets the section\n"); return 1; }
  while (hits < nret && ok) {
    if (arf_cmp_si(arb_midref(t), 100) > 0) { ok = 0; snprintf(fail, sizeof fail, "no return before t = 100"); break; }
    arb_set(hh, h);
    int valid = 0;
    for (int tries = 0; tries < 30 && !valid; tries++) {
      /* hull X of the set */
      for (int i = 0; i < 3; i++) { arb_set(Xh + i, c + i); for (int j = 0; j < 3; j++) arb_addmul(Xh + i, arb_mat_entry(Bm, i, j), R + j, PREC); }
      arb_zero(H01); arb_union(H01, H01, hh, PREC);   /* [0, h] */
      field(F, Xh);
      for (int i = 0; i < 3; i++) { arb_mul(W + i, H01, F + i, PREC); arb_add(W + i, W + i, Xh + i, PREC); inflate(W1 + i, W + i, 0.5); }
      for (int it = 0; it < 6 && !valid; it++) {
        field(F, W1);
        int in = 1;
        for (int i = 0; i < 3; i++) { arb_mul(Wn + i, H01, F + i, PREC); arb_add(Wn + i, Wn + i, Xh + i, PREC); in &= arb_contains(W1 + i, Wn + i); }
        if (in) { valid = 1; _arb_vec_set(W, Wn, 3); }
        else for (int i = 0; i < 3; i++) inflate(W1 + i, Wn + i, 1.0);
      }
      if (!valid) arb_mul_2exp_si(hh, hh, -1);
    }
    if (!valid) { ok = 0; snprintf(fail, sizeof fail, "Picard enclosure failed at t ~ %g", arf_get_d(arb_midref(t), ARF_RND_NEAR)); break; }
    /* Taylor data */
    taylor(cc, NULL, c, N);
    taylor(cW, NULL, W, N + 1);
    { arb_ptr dummy = _arb_vec_init(3 * (N + 2)); taylor(dummy, DX, Xh, N); _arb_vec_clear(dummy, 3 * (N + 2)); }
    /* section */
    arb_sub(tmp, W + 2, ZSEC, PREC);
    int npieces = arb_contains_zero(tmp) ? m : 1;
    for (int p = 0; p < npieces && ok; p++) {
      int s_piece;
      if (npieces == 1) {
        s_piece = arb_is_positive(tmp) ? 1 : -1;
        if (in_run) { /* close the run */
          if (run_sign < 0 && run_prev == 1 && s_piece == -1) {
            hits++;
            arb_t yx, xy; arb_init(yx); arb_init(xy);
            arb_sub(yx, runy, runx, PREC); arb_mul(xy, runx, runy, PREC); arb_submul(xy, BETA, ZSEC, PREC);
            int tr = arb_is_negative(xy);
            char got = arb_is_positive(yx) ? 'L' : arb_is_negative(yx) ? 'R' : '?';
            char want = (hits - 1 < (int)strlen(pattern)) ? pattern[hits - 1] : '?';
            int match = (want == '?') || (want == got);
            printf("hit %d ", hits); pr("t", runt); printf(" "); pr("x", runx); printf(" "); pr("y", runy); printf(" ");
            pr("y-x", yx); printf(" "); pr("xy-beta*zsec", xy); printf(" side=%c want=%c%s%s\n", got, want, tr ? "" : " TRANSVERSALITY-FAIL", match ? "" : " PATTERN-FAIL");
            if (ok && !(tr && match)) { ok = 0; snprintf(fail, sizeof fail, "hit %d%s%s", hits, tr ? "" : " transversality", match ? "" : " pattern"); }
            arb_clear(yx); arb_clear(xy);
          } else if (!((run_sign < 0 && run_prev == 1 && s_piece == 1) || (run_sign > 0 && run_prev == -1) || (run_sign > 0 && run_prev == 1 && s_piece == 1) || (run_sign < 0 && run_prev == -1 && s_piece == -1))) {
            ok = 0; snprintf(fail, sizeof fail, "inconsistent run (sign %d, from %d to %d)", run_sign, run_prev, s_piece);
          }
          in_run = 0;
        }
        cur_side = s_piece;
        continue;
      }
      /* piece p of m: tau in [p h/m, (p+1) h/m] */
      arb_mul_si(ta, hh, p, PREC); arb_div_si(ta, ta, m, PREC); arb_mul_si(tb, hh, p + 1, PREC); arb_div_si(tb, tb, m, PREC);
      arb_union(tau, ta, tb, PREC);
      enclose(enc, NULL, tau, cc, DX, cW, Bm, R);
      for (int i = 0; i < 3; i++) { /* intersect with the tube W, both are enclosures */
        arb_t isx; arb_init(isx); if (arb_intersection(isx, enc + i, W + i, PREC)) arb_set(enc + i, isx); arb_clear(isx); }
      arb_sub(tmp, enc + 2, ZSEC, PREC);
      if (!arb_contains_zero(tmp)) {
        s_piece = arb_is_positive(tmp) ? 1 : -1;
        if (in_run) {
          if (run_sign < 0 && run_prev == 1 && s_piece == -1) {
            hits++;
            arb_t yx, xy; arb_init(yx); arb_init(xy);
            arb_sub(yx, runy, runx, PREC); arb_mul(xy, runx, runy, PREC); arb_submul(xy, BETA, ZSEC, PREC);
            int tr = arb_is_negative(xy);
            char got = arb_is_positive(yx) ? 'L' : arb_is_negative(yx) ? 'R' : '?';
            char want = (hits - 1 < (int)strlen(pattern)) ? pattern[hits - 1] : '?';
            int match = (want == '?') || (want == got);
            printf("hit %d ", hits); pr("t", runt); printf(" "); pr("x", runx); printf(" "); pr("y", runy); printf(" ");
            pr("y-x", yx); printf(" "); pr("xy-beta*zsec", xy); printf(" side=%c want=%c%s%s\n", got, want, tr ? "" : " TRANSVERSALITY-FAIL", match ? "" : " PATTERN-FAIL");
            if (ok && !(tr && match)) { ok = 0; snprintf(fail, sizeof fail, "hit %d%s%s", hits, tr ? "" : " transversality", match ? "" : " pattern"); }
            arb_clear(yx); arb_clear(xy);
          } else if (!((run_sign < 0 && run_prev == 1 && s_piece == 1) || (run_sign > 0 && run_prev == -1) || (run_sign > 0 && run_prev == 1 && s_piece == 1) || (run_sign < 0 && run_prev == -1 && s_piece == -1))) {
            ok = 0; snprintf(fail, sizeof fail, "inconsistent run (sign %d, from %d to %d)", run_sign, run_prev, s_piece);
          }
          in_run = 0;
          if (hits >= nret) break;
        }
        cur_side = s_piece;
      } else {
        /* the piece meets the section: z' must have one sign on it */
        arb_mul(zd, enc + 0, enc + 1, PREC); arb_submul(zd, BETA, enc + 2, PREC);
        int g = arb_is_negative(zd) ? -1 : arb_is_positive(zd) ? 1 : 0;
        if (g == 0) { ok = 0; snprintf(fail, sizeof fail, "z' of indefinite sign where the set meets the section, t ~ %g", arf_get_d(arb_midref(t), ARF_RND_NEAR)); break; }
        arb_add(ta, t, tau, PREC);
        if (!in_run) { in_run = 1; run_sign = g; run_prev = cur_side; arb_set(runx, enc + 0); arb_set(runy, enc + 1); arb_set(runt, ta); }
        else if (g != run_sign) { ok = 0; snprintf(fail, sizeof fail, "z' changes sign inside one crossing run"); break; }
        else { arb_union(runx, runx, enc + 0, PREC); arb_union(runy, runy, enc + 1, PREC); arb_union(runt, runt, ta, PREC); }
      }
    }
    if (!ok || hits >= nret) break;
    /* image of the step: T(c) + E + J B R, then Lohner */
    enclose(v, Mj, hh, cc, DX, cW, Bm, R);
    /* v currently includes M R; recompute the centre part without it */
    {
      arb_t p; arb_init(p); arb_one(p);
      for (int i = 0; i < 3; i++) arb_zero(v + i);
      for (slong k = 0; k <= N; k++) { for (int i = 0; i < 3; i++) arb_addmul(v + i, cc + 3 * k + i, p, PREC); arb_mul(p, p, hh, PREC); }
      for (int i = 0; i < 3; i++) arb_addmul(v + i, cW + 3 * (N + 1) + i, p, PREC);
      arb_clear(p);
    }
    if (!lohner(c, Bm, R, v, Mj)) { ok = 0; snprintf(fail, sizeof fail, "QR inverse failed"); break; }
    arb_add(t, t, hh, PREC);
    steps++;
    for (int i = 0; i < 3; i++) if (!arb_is_finite(R + i) || mag_cmp_2exp_si(arb_radref(R + i), 4) > 0) { ok = 0; snprintf(fail, sizeof fail, "set width blew up at t ~ %g", arf_get_d(arb_midref(t), ARF_RND_NEAR)); }
  }
  printf("steps=%ld\n", steps);
  if (ok && hits >= nret) { printf("CERTIFIED\n"); return 0; }
  if (!fail[0]) snprintf(fail, sizeof fail, "stopped after %d hits", hits);
  printf("NOT CERTIFIED: first failure at %s\n", fail);
  return 1;
}
